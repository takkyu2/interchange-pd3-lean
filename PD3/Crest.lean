module

public import PD3.AdaptiveArcs

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Real Pin TraceArc Gap.Wind
variable {s : ℝ} {n t j i : ℕ} {x : Loc} {ω : Ω}


def crest (s : ℝ) (n : ℕ) (ω : Ω) := maximum s n 0 ω ^ 2 / V n

theorem crest_nn (s : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ crest s n ω :=
  div_nonneg (sq_nonneg _) (V_pos n).le

theorem crest_int (hs : 0 < s) (n : ℕ) : Integrable (crest s n) (law 3 s) := by
  refine (total_stats hs n).1.mono'
    (((max_meas s n 0).pow_const 2).div_const _).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  change ‖crest s n ω‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (crest_nn ..)]
  exact max_price ..

theorem crest_slow :
    ∀ᶠ s : ℝ in atTop, Polylog (fun n => ∫ ω, crest s n ω ∂law 3 s) := by
  filter_upwards [total_small,eventually_gt_atTop 0] with s v hs
  refine v.mono (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (integral_nonneg (crest_nn s n))]
  exact integral_mono (crest_int hs n) (total_stats hs n).1 (max_price s n)

theorem path_crest {i : ℕ} (h : x ∈ cycleAt s n ω i) (u : unitInterval) :
    (pathAt s n ω i x u 0)^2 ≤ crest s n ω := by
  have p := pow_le_pow_left₀ (abs_nonneg _) (TraceArc.interpolate s n 0 ω h u) 2
  rwa [sq_abs,div_pow,sq_sqrt (V_pos n).le] at p

end Dyadic

end PD3
