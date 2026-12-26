module

public import PD3.GridLimit
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open ProbabilityTheory
open scoped NNReal

theorem smooth_eval {w : Raw} (h : GridRegular w) (t : ℝ) :
    smooth w t = dyadicLimit w t :=
  ContinuousMap.mkD_apply_of_continuous h.continuous

theorem smooth_meas : AEMeasurable smooth gauss := by
  obtain ⟨s,ha,hm,hg⟩ := grid_regular.exists_measurable_mem
  refine ⟨s.indicator smooth, ContinuousMap.measurable_iff_eval.mpr ?_,?_⟩
  · intro t
    apply measurable_of_tendsto_metrizable (f := fun n => s.indicator (fun w => stair n w t))
      (fun n => (measurable_pi_apply _).indicator hm)
    apply tendsto_pi_nhds.mpr
    intro w
    by_cases hw : w ∈ s
    · simp only [Set.indicator_of_mem hw, smooth_eval (hg _ hw)]
      exact (hg _ hw).tendsto t
    simp only [Set.indicator_of_notMem hw, ContinuousMap.zero_apply]
    exact tendsto_const_nhds
  filter_upwards [ha] with w hw using (Set.indicator_of_mem hw smooth).symm

instance wiener_probability : IsProbabilityMeasure wiener :=
  (Measure.isProbabilityMeasure_map_iff smooth_meas).mpr gauss_prob

theorem realization (t : ℝ≥0) :
    (fun w : Raw => w t) =ᵐ[gauss] (fun w => smooth w t) := by
  filter_upwards [grid_regular,stair_eval t] with w hg ht
  exact (tendsto_nhds_unique ht (hg.tendsto _)).trans (smooth_eval hg _).symm

def brown (t : ℝ≥0) (w : Noise) : ℝ := w t

theorem brown_pre : IsPreBrownianReal brown wiener := by
  have h := coordinates.congr realization
  constructor
  intro I
  have meas : Measurable (fun w : Noise => I.restrict (brown · w)) := by
    refine Measurable.of_eval fun i => ?_
    exact (show Continuous (fun w : Noise => w (i.val:ℝ)) by fun_prop).measurable
  refine ⟨meas.aemeasurable,?_⟩
  rw [wiener, AEMeasurable.map_map_of_aemeasurable meas.aemeasurable smooth_meas]
  exact (h.hasLaw I).map_eq

theorem brown_motion : IsBrownianReal brown wiener :=
  ⟨brown_pre, Eventually.of_forall fun w => w.continuous.comp NNReal.continuous_coe⟩

end PD3
