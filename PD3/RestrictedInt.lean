module

public import PD3.ShortBill

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin PD3.Dyadic
variable {s : ℝ} {n m a M i : ℕ} {ω : Ω} {C : Finset Loc}

theorem restricted_int (hs : 0 < s) (a M m : ℕ) {x : Loc} (hx : x ∈ sites 3 n) :
    Integrable (restrictedTerm s n a M m x) (law 3 s) := by
  have v : Measurable (restrictedTerm s n a M m x) :=
    measurable_obs s n fun _ f l =>
      (if Long f x (m-1) then (((∑ i ∈ range m, l (f^[i] x)) 0:ℤ):ℝ)^2 else 0) *
        ind (a+m < (orbitIn (sites 3 n) f x).card ∧ (orbitIn (sites 3 n) f x).card ≤ M)
  refine (site_int hs n (m-1) m hx).mono' v.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (term_nn ..),restrictedTerm]
  exact mul_le_of_le_one_right (by unfold siteTerm timeSq; split <;> positivity) (ind_mem _).2

theorem billAt_int (hs : 0 < s) (a M : ℕ) {x : Loc} (hx : x ∈ sites 3 n) :
    Integrable (fun ω => billAt s n a M ω x) (law 3 s) :=
  (integrable_finsetSum (range (scales n))
    (fun i _ => (restricted_int hs a M (2^i) hx).div_const ((2:ℝ)^i))).const_mul 4

theorem bill_int (hs : 0 < s) (n a M : ℕ) :
    Integrable (arcBill s n a M) (law 3 s) :=
  (integrable_finsetSum (sites 3 n) (fun _ h => billAt_int hs a M h)).div_const (V n)

theorem short_int (hs : 0 < s) (n M : ℕ) : Integrable (shortEnergy s n M) (law 3 s) := by
  unfold shortEnergy
  simpa only [pow_one] using part_moments hs n 1 (fun C => C.card ≤ M)

theorem short_nn (s : ℝ) (n M : ℕ) (ω : Ω) : 0 ≤ shortEnergy s n M ω :=
  sum_nonneg fun _ _ => energy_nonneg ..

end Gap.Wind

end PD3
