module

public import PD3.PowerBillSum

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
/-- The set of fixed pins may overlap the extra pins in any way.
The cost of removing any one extra pin, summed over candidates,
is at most twice the diagonal plus twice the mixed price. -/
theorem remove_all (a : 0 ≤ l) (q : ∀ i, 0 ≤ ρ i) (U R : Finset S) (s : R ⊆ U) :
    (∑ x ∈ R, l * (diagonal c (P ∪ U.erase x) ρ g w e -
        diagonal c (P ∪ U) ρ g w e)) ≤
      2 * (diagonal c (P ∪ U) ρ g w e +
        joinPrice e l * arcInteraction c (P ∪ U) ρ g w e) := by
  apply le_trans _ (charges c (P ∪ U) ρ g w e a q)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s.trans subset_union_right)
    fun x _ _ => charge_pos c (P ∪ U) ρ g w e a q x)
  refine sum_le_sum fun x _ => ?_
  by_cases h : x ∈ P
  · rw [show P ∪ U.erase x = P ∪ U by
        ext z
        by_cases d : z = x
        · simp [d,h]
        simp [d], sub_self,mul_zero]
    exact charge_pos c (P ∪ U) ρ g w e a q x
  rw [show P ∪ U.erase x = (P ∪ U).erase x by
    ext z
    by_cases d : z = x
    · simp [d,h]
    simp [d]]
  exact deletion c _ ρ g w e a q x

end Current.Moment

end PD3
