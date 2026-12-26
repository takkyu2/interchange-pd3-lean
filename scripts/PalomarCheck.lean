module

import Solution

/-! Independent use of the reported theorem. No import of the Challenge. -/

open Filter Topology
open Interchange3D

example :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Ranked s ∧ RankedEnds s K ∧ NoMiddle s ∧ FiniteWindow s ∧
        Together.Simultaneous s K ∧ Together.GivenLaw (theta 3 s) K ∧
        Isotropy.Rate s K ∧ Together.Pinned.Split K ∧
        ∀ M : ℕ → ℕ, Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0) →
          SmallCycles.Negligible s M :=
  ranked_paths_and_winding

/- Recover the original specification from the statement of record. -/
example : PD3.StrongTheorem := by
  obtain ⟨s₀,h₀,H⟩ := ranked_paths_and_winding
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨K,c,_⟩ := H s hs
  exact ⟨K,(conclusions_iff s K).mp c⟩

example (s K : ℝ) : PD3.Conclusions s K ↔ Conclusions s K := (conclusions_iff s K).symm
example (s : ℝ) (M : ℕ → ℕ) :
    PD3.SmallCycles.Negligible s M ↔ SmallCycles.Negligible s M :=
  (negligible_iff s M).symm

#check Interchange3D.ranked_paths_and_winding
#print axioms Interchange3D.ranked_paths_and_winding
#print axioms Interchange3D.conclusions_iff
#print axioms Interchange3D.simultaneous_iff
#print axioms Interchange3D.negligible_iff
#print axioms PD3.three_dimensional_with_tails
#print axioms PD3.three_dimensional_joint
