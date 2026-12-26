module

public import PD3.HarmonicEdge
public import PD3.PoissonWire

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Harmonic

open Toth34 Toth34.Route Toth34.Readers Current

variable {S I : Type} [Fintype S] [DecidableEq I] [Fintype I]
  {C : Wiring S I} {p : I → Law Bool}
  {x : S → Coord} {u : S → ℝ} {w : Fin 3 → S → S → ℝ}
  {c : S → S → ℝ} {r d : ℝ}

def Caloric (C : Wiring S I) (p : I → Law Bool) (x : S → Coord) (u : S → ℝ) :=
  ∀ z, 0 < rise (x z) → transition C p u z = u z

def Fits (C : Wiring S I) (p : I → Law Bool) (x : S → Coord)
    (w : Fin 3 → S → S → ℝ) (c : S → S → ℝ) (r : ℝ) :=
  ∀ b, 0 < (joint p).mass b → ∀ z,
    Shift r (x z) (x (C.perm b z)) (fun i => w i z (C.perm b z)) (c z (C.perm b z))

def loss (C : Wiring S I) (p : I → Law Bool) (r d : ℝ) (x : S → Coord) (u : S → ℝ) :=
  ∑ z, (joint p).E fun b => edgeLoss r d (x z) (u z) (u (C.perm b z))

def expense (C : Wiring S I) (p : I → Law Bool) (c : S → S → ℝ)
    (x : S → Coord) (u : S → ℝ) :=
  ∑ z, (joint p).E fun b =>
    debit (x z) (x (C.perm b z)) (c z (C.perm b z)) (u z) (u (C.perm b z))

def force (C : Wiring S I) (p : I → Law Bool) (w : S → S → ℝ) (u : S → ℝ) :=
  ∑ z, drift C p w z * u z

def trial (r d : ℝ) (x : S → Coord) (u : S → ℝ) (i : Fin 3) (z : S) :=
  spur r d (x z) (u z) i

omit [Fintype S] in
theorem cancel_linear (h : Caloric C p x u) (r d : ℝ) (z : S) :
    (joint p).E (fun b => bump (x z) * slope r d (u z) * (u (C.perm b z)-u z)) = 0 := by
  rw [Law.const_mul,Law.sub,Law.const,← transition]
  rcases le_or_gt (rise (x z)) 0 with m|m
  · simp [bump,max_eq_left m]
  simp [h z m]

theorem centered_jumps (h : Caloric C p x u) (r d : ℝ) :
    (∑ z, (joint p).E fun b =>
      bump (x (C.perm b z)) * cap r d (u (C.perm b z)) - bump (x z) * cap r d (u z) -
      bump (x z) * slope r d (u z) * (u (C.perm b z)-u z)) = 0 := by
  simp only [Law.sub,cancel_linear h,sub_zero,Law.const,sum_sub_distrib]
  exact sub_eq_zero.mpr (doubly C p (fun y => bump (x y) * cap r d (u y)))

theorem box_energy (hr : 1 ≤ r) (hd : 0 ≤ d) (hu : d ≤ 1)
    (f : Fits C p x w c r) (h : Caloric C p x u) :
    loss C p r d x u + (∑ i, force C p (w i) (trial r d x u i)) ≤
      1001*d * expense C p c x u := by
  rw [← zero_add (1001*d * _),← centered_jumps h r d]
  unfold loss force drift row trial expense
  rw [sum_comm (f := fun i z => _ * spur r d (x z) (u z) i),← sum_add_distrib,mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  simp_rw [← Law.mul_const]
  rw [← Law.sum,← Law.add,← Law.const_mul,← Law.add]
  exact (joint p).mono_on fun b g => jump_error hr hd hu (f b g z) _ _

theorem expense_nn (f : Fits C p x w c r) (u : S → ℝ) : 0 ≤ expense C p c x u := by
  apply sum_nonneg
  intro z _
  rw [← (joint p).const 0]
  refine (joint p).mono_on fun b g => ?_
  dsimp only [debit]
  split
  · exact add_nonneg (f b g z).1 (sq_nonneg _)
  exact le_rfl

theorem trial_energy (hr : 1 ≤ r) (hd : 0 ≤ d) (hu : d ≤ 1)
    (f : Fits C p x w c r) (u : S → ℝ) (i : Fin 3) :
    dissipation C p (trial r d x u i) ≤ 500000*d^2 * expense C p c x u := by
  unfold expense dissipation
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← Law.const_mul]
  exact (joint p).mono_on fun b g => jump_cost hr hd hu (f b g z) _ _ i

end Gap.Harmonic

end PD3
