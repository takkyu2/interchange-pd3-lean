module

public import PD3.PoissonWire
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
/-- This is a comparison operator only. The same frozen configuration is
still used on the left hand side of the pin-current identity. -/
def stepCost (c : Wiring S G) (p : G → Law Bool) (g : S → S → ℝ)
    (F : S → ℝ → ℝ) (z : S) (t : ℝ) :=
  (joint p).E (fun w => F (c.perm w z) (t + row c g w z))

/-- A fresh independent choice at each step, stopped on entry into P.
The terminal reward is counted only if the stop occurs before time n. -/
def stop (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ)
    (B : ℝ → ℝ) : ℕ → S → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, z, t => if z ∈ P then B t else stepCost c p g (stop c p P g B n) z t

/-- Positive-time first hit by step n. Starting at a pin is allowed. -/
def fresh (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ)
    (B : ℝ → ℝ) (n : ℕ) (z : S) :=
  stepCost c p g (stop c p P g B n) z 0

def equation (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ)
    (B : ℝ → ℝ) (F : S → ℝ → ℝ) : Prop :=
  ∀ z t, F z t = if z ∈ P then B t else stepCost c p g F z t

def change (a : ℝ) (F : S → ℝ → ℝ) (z : S) (t : ℝ) := F z (t+a)-F z t

def quadratic (F : S → ℝ → ℝ) : Prop :=
  ∀ a b d z t, change d (change b (change a F)) z t = 0

variable {c p} {P : Finset S} {g : S → S → ℝ} {F H : S → ℝ → ℝ} {B : ℝ → ℝ}

omit [DecidableEq S] [Fintype S] in
theorem change_step (c : Wiring S G) (p : G → Law Bool) (g : S → S → ℝ)
    (F : S → ℝ → ℝ) (a : ℝ) :
    change a (stepCost c p g F) = stepCost c p g (change a F) := by
  funext z t
  simp only [stepCost,change,Law.sub,add_right_comm t a]

omit [Fintype S] in
theorem equation.change_zero (h : equation c p P g (fun _ => 0) F) (a : ℝ) :
    equation c p P g (fun _ => 0) (change a F) := by
  intro z t
  rw [← change_step,change,change,h z (t+a),h z t]
  split <;> simp

theorem equation.zero (h : Grounded c p P) (e : equation c p P g (fun _ => 0) F)
    (flat : ∀ a z t, change a F z t = 0) : ∀ z t, F z t = 0 := by
  have b (z t) : F z t = F z 0 := by
    simpa [change] using sub_eq_zero.mp (flat t z 0)
  have a : operator c p P (fun z => F z 0) = 0 := by
    funext z
    have f := e z 0
    by_cases k : z ∈ P
    · simpa [operator,k] using f
    simp only [k,ite_false,stepCost] at f
    have t : F z 0 = transition c p (fun y => F y 0) z :=
      f.trans ((joint p).congr fun w => b _ _)
    simp [operator,k,t]
  have u := h.injective (a.trans (map_zero _).symm)
  exact fun z t => (b z t).trans (congrFun u z)

theorem equation.unique (h : Grounded c p P) (e : equation c p P g B F)
    (b : equation c p P g B H) (r : quadratic F) (s : quadratic H) : F = H := by
  have a : equation c p P g (fun _ => 0) (F-H) := by
    intro z t
    simp only [Pi.sub_apply,stepCost,Law.sub]
    rw [e z t,b z t]
    split <;> simp [stepCost]
  have q : quadratic (F-H) := by
    intro i j k z t
    have u := r i j k z t
    have v := s i j k z t
    simp only [change,Pi.sub_apply] at u v ⊢
    linarith
  have z := equation.zero h a (fun i => equation.zero h (a.change_zero i)
    (fun j => equation.zero h ((a.change_zero i).change_zero j) (q i j)))
  exact funext fun x => funext fun t => sub_eq_zero.mp (z x t)

end Current

end PD3
