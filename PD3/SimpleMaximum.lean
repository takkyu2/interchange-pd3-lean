module

public import PD3.RootSymmetry

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Real Pin TraceArc Gap.Wind
variable {s : ℝ} {n t j i : ℕ} {x : Loc} {ω : Ω}


theorem root_eq_avg (hs : 0 < s) (n t : ℕ) :
    (∫ ω, rootMax s n t 0 ω ∂law 3 s) = ∫ ω, rootAverage s n t ω ∂law 3 s := by
  unfold rootAverage
  rw [integral_div,integral_finsetSum _ (fun _ h => root_int hs t h),
    sum_congr rfl (fun _ hx => root_origin hs t hx),sum_const,nsmul_eq_mul,size_eq]
  exact (mul_div_cancel_left₀ _ (V_pos n).ne').symm

theorem root_bound (hs : 0 < s) (t : ℕ) (hx : x ∈ sites 3 n) :
    (∫ ω, rootMax s n t x ω ∂law 3 s) ≤ t * ∫ ω, total s n ω ∂law 3 s := by
  rw [root_origin hs t hx,root_eq_avg hs,← integral_const_mul]
  exact integral_mono (root_avg_int hs n t) ((total_stats hs n).1.const_mul _) (root_price s n t)

/-- Stop at or before the first return. The estimate covers every start
chosen independently of the clocks and every deterministic time budget. -/
theorem root_slow :
    ∀ᶠ s : ℝ in atTop, ∃ k : ℕ, ∀ᶠ n in atTop, ∀ t : ℕ, ∀ x ∈ sites 3 n,
      (∫ ω, rootMax s n t x ω ∂law 3 s) ≤ t * logSide n ^ k := by
  filter_upwards [total_small,eventually_gt_atTop 0] with s v hs
  obtain ⟨k,z⟩ := v
  refine ⟨k,z.mono fun n hn t x hx => ?_⟩
  exact (root_bound hs t hx).trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hn.2) (Nat.cast_nonneg _))

end Dyadic

end PD3
