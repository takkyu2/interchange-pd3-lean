module

public import PD3.ResolChange
public import PD3.ResolDerivative

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3



open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
open Damped
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

variable (c : Wiring S G) (p : G → Law Bool) (P A : Finset S) (r : ℝ)

abbrev left (x : S) : S → ℝ := fun z => kernel c p P A r z x
abbrev right (x : S) : S → ℝ := kernel c p P A r x

def link (x y : S) (e : S → ℝ) := mix r A (left c p P A r x) (right c p P A r y) e

def anchor (η : S → S → ℝ) (x : S) :=
  (1 + r * ind (x ∈ A)) * link c p P A r x x (η x)

variable {c p P A r} {η : S → S → ℝ}

theorem through (g : S → S → ℝ) (f : S → S → S → ℝ)
    (k : S → S → ℝ)
    (u : S → S → ℝ)
    (q : ∀ w, 0 < (joint p).mass w → ∀ x z, z ∈ A →
      k x (c.perm w x) - (u z (c.perm w x) - u z x) =
      g x (c.perm w x) * f x (c.perm w x) z)
    (h : Grounded c p P) (m : 0 ≤ r) :
    slope c p P A r k = ∑ x, (joint p).E fun w =>
      row c g w x * link c p P A r x (c.perm w x) (f x (c.perm w x)) := by
  have e (z) (t : z ∈ A) : route c p P A r z k =
      route c p P A r z (fun i j => g i j * f i j z) := by
    rw [← gauge h m A z (u z)]
    refine sum_congr rfl fun x _ => congrArg (_ * ·) ?_
    apply Law.congr_on
    intro w b
    exact congrArg (· * _) (q w b x z t)
  rw [slope,sum_congr rfl e]
  simp only [route,link,mix,left,right,row,mul_sum,Law.sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  simp only [← Law.const_mul]
  exact Law.congr _ fun w => by ring

variable (h : Grounded c p P) (m : 0 ≤ r)
include h m

theorem anchor_zero (A : Finset S) (η : S → S → ℝ) (b : x ∈ P) :
    anchor c p P A r η x = 0 := by
  simp [anchor,link,mix,right,boundary h m A _ b]

theorem link_bound {B : ℝ} {e : S → ℝ}
    (b : ∀ z ∈ A, |e z| * kernel c p P A r y z ≤ B) :
    |link c p P A r x y e| ≤ max B 0 := by
  unfold link mix
  rw [abs_mul,abs_of_nonneg m]
  apply le_trans _ (mul_le_of_le_one_right (le_max_right B 0) (col_mass h m A x))
  rw [mul_left_comm (max B 0), mul_sum (a := max B 0)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun z t => ?_)) m
  simp only [left,right,abs_mul,abs_of_nonneg (nonneg h m A _ _)]
  rw [mul_comm (max B 0)]
  exact mul_le_mul_of_nonneg_left ((b z t).trans (le_max_left ..)) (nonneg h m A _ _)

theorem reversed (A : Finset S) (z : S) (b : y ∉ P)
    (q : ∀ w, 0 < (joint p).mass w → c.perm w x = y) :
    (1+r*ind (y ∈ A)) * kernel c p P A r z y - kernel c p P A r z x =
      ind (z = y) := by
  let u := fun i => ind (i = y)
  have d : ∀ i ∈ P, u i = 0 := fun i t => ind_false (fun e => b (e ▸ t))
  have e (i) : transition c p u i = ind (i = x) := by
    unfold transition
    rw [← Law.const (joint p) (ind (i = x))]
    refine Law.congr_on _ fun w l => ?_
    simp [u,show c.perm w i = y ↔ i = x from (q w l) ▸
      (c.perm w).injective.eq_iff]
  have t := adjoint_pair h m A z u d
  dsimp only at t
  simp only [e,mul_sub,sum_sub_distrib] at t
  simp [u,ind] at t
  rw [← show u z = ind (z = y) from rfl]
  simp only [u,ind]
  split_ifs at * <;> linarith


theorem anchor_idle (q : ∀ w, 0 < (joint p).mass w → c.perm w x = y)
    (d : η x x = 0) (k : η y y = 0) (s : η x = η y) :
    anchor c p P A r η x = anchor c p P A r η y := by
  simp only [anchor,link,mix,left,right,mul_left_comm (1 + _) r,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases l : z = x
  · subst z
    simp [← s,d]
  by_cases g : z = y
  · subst z
    simp [s,k]
  calc
    _ = (r * (kernel c p P A r z x * (η y z * kernel c p P A r y z))) := by
      by_cases a : x ∈ P
      · simp [opposite h m A z a]
      have e := poisson h m A z a
      have i : transition c p (fun j => kernel c p P A r j z) x = kernel c p P A r y z := by
        unfold transition
        rw [← Law.const (joint p) (kernel c p P A r y z)]
        exact Law.congr_on _ fun w u => congrArg (fun j => kernel c p P A r j z) (q w u)
      rw [i,ind_false (Ne.symm l)] at e
      have f : kernel c p P A r y z = (1+r*ind (x ∈ A)) * kernel c p P A r x z := by
        unfold ind
        split_ifs at * <;> linarith
      rw [f,s]
      ring
    _ = _ := by
      by_cases a : y ∈ P
      · simp [boundary h m A z a]
      have e := reversed h m A z a q
      rw [ind_false g] at e
      rw [← sub_eq_zero.mp e]
      ring

end Resol
end Current

end PD3
