module

public import PD3.Absorb

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

variable {g : S → S → ℝ}

omit [DecidableEq S] in
theorem work_nonneg (c : Wiring S G) (p : G → Law Bool) (u : S → ℝ) :
    0 ≤ dissipation c p u := sum_nonneg fun _ _ => (joint p).nonneg_E fun _ => sq_nonneg _

theorem potential_work (h : Grounded c p P) (g : S → S → ℝ) :
    dissipation c p (potential c p P g) =
      2 * ∑ z, potential c p P g z * drift c p g z := by
  rw [dissipation_eq]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  by_cases a : z ∈ P
  · simp [potential_zero h _ _ a]
  rw [potential,green_interior h _ a]

omit [DecidableEq S] in
theorem square_correct (c : Wiring S G) (p : G → Law Bool) (u : S → ℝ) (g : S → S → ℝ) :
    freshEnergy c p (correct g u) ≤ 2 * freshEnergy c p g + 2 * dissipation c p u := by
  unfold freshEnergy dissipation
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← Law.const_mul,← Law.const_mul,← Law.add]
  refine (joint p).mono fun w => ?_
  simp only [row,correct]
  linarith only [sq_nonneg (g z (c.perm w z) - (u (c.perm w z) - u z))]

theorem dual_energy (h : Grounded c p P) {R : ℝ}
    (q : ∀ u : S → ℝ, (∀ z ∈ P, u z = 0) →
      4 * (∑ z, u z * drift c p g z) ≤ R + dissipation c p u) :
    energy c p P g ≤ 2 * freshEnergy c p g + 2 * R := by
  refine (square_correct c p (potential c p P g) g).trans ?_
  linarith only [q _ (potential_zero h g),potential_work h g]

/-- The divergence test is required only away from the pins. -/
def Represents (c : Wiring S G) (p : G → Law Bool) (P : Finset S)
    (g B : S → S → ℝ) : Prop :=
  ∀ u : S → ℝ, (∀ z ∈ P, u z = 0) →
    (∑ z, (joint p).E fun w => row c B w z * (u z - u (c.perm w z))) =
      ∑ z, u z * drift c p g z

omit [DecidableEq S] in
theorem fresh_add (c : Wiring S G) (p : G → Law Bool) (g k : S → S → ℝ) :
    freshEnergy c p (fun z y => g z y + k z y) ≤
      2 * freshEnergy c p g + 2 * freshEnergy c p k := by
  unfold freshEnergy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← Law.const_mul,← Law.const_mul,← Law.add]
  refine (joint p).mono fun w => ?_
  simp only [row]
  linarith only [sq_nonneg (g z (c.perm w z) - k z (c.perm w z))]

/-- Sharp comparison by shifting the potential gradient by a flow.
On a free switch one may split the required current equally at its
two output ports, even when the gate probability is very small. -/
theorem flow_energy (h : Grounded c p P) {B : S → S → ℝ} (q : Represents c p P g B) :
    energy c p P g ≤ 2 * freshEnergy c p (fun z y => g z y - B z y) +
      2 * freshEnergy c p B := by
  let u := potential c p P g
  have e : freshEnergy c p (correct B u) = freshEnergy c p B := by
    have d : freshEnergy c p (correct B u) =
        freshEnergy c p B + dissipation c p u -
        2 * ∑ z, (joint p).E fun w => row c B w z * (u z - u (c.perm w z)) := by
      unfold freshEnergy dissipation
      rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [← Law.const_mul,← Law.add,← Law.sub]
      refine (joint p).congr fun w => ?_
      simp only [row,correct]
      ring
    rw [d,q u (potential_zero h g),potential_work h g]
    exact add_sub_cancel_right ..
  have r : correct g u = fun z y => (g z y - B z y) + correct B u z y := by
    funext z y
    unfold correct
    ring
  rw [energy,r]
  exact (fresh_add c p (fun z y => g z y - B z y) (correct B u)).trans_eq (by rw [e])


end Current

end PD3
