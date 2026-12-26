module

public import PD3.PowerIncident

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] (c : Wiring S G) (P : Finset S)
  (ρ : ι → ℝ) (g : ι → S → S → ℝ) (w : G → Bool)
variable {x y : S} {U : Finset S} (e : ℕ) {l : ℝ}

omit [Fintype G] in
theorem charges (a : 0 ≤ l) (q : ∀ i, 0 ≤ ρ i) :
    (∑ x ∈ P, charge c P ρ g w e l x) ≤
      2 * (diagonal c P ρ g w e + joinPrice e l * arcInteraction c P ρ g w e) := by
  let v := incident c P ρ g w e l
  let f := tip (c.perm w) P
  have k : Set.InjOn f ↑P := fun _ h _ t => tip_inj h t
  have t : ∑ y ∈ P, v (f y) ≤ ∑ y ∈ P, v y := by
    rw [← sum_image k]
    exact sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr fun _ j => tip_pin (pin_live _ j))
      (fun y j _ => incident_nonneg c P ρ g w e a q j)
  have m : ∑ y ∈ P, v y ≤ diagonal c P ρ g w e + joinPrice e l * arcInteraction c P ρ g w e := by
    unfold v incident diagonal arcInteraction
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add (le_add_of_nonneg_left (sum_nonneg fun _ _ => pow_nonneg (qpos q _) _)) le_rfl
  unfold charge
  rw [sum_comm]
  refine (sum_le_sum fun y hy => fees_at c P ρ g w e a q hy).trans ?_
  rw [sum_add_distrib,two_mul]
  exact add_le_add (t.trans m) m

end Current.Moment

end PD3
