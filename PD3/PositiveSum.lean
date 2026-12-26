module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open scoped ENNReal

/-- A real-valued Tonelli lemma that also proves summability before using the real tsum. -/
theorem positive_sum {A : Type*} [MeasurableSpace A] {μ : Measure A} {F : ℕ → A → ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hp : ∀ i x, 0 ≤ F i x)
    (hs : Summable fun i => ∫ x, F i x ∂μ) :
    (∀ᵐ x ∂μ, Summable (fun i => F i x)) ∧
    Integrable (fun x => ∑' i, F i x) μ ∧
    HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, (∑' i, F i x) ∂μ) := by
  have hm (i) : AEMeasurable (fun x => ENNReal.ofReal (F i x)) μ :=
    (hi i).aemeasurable.ennreal_ofReal
  have a : (∫⁻ x, ∑' i, ENNReal.ofReal (F i x) ∂μ) < ∞ := by
    rw [lintegral_tsum hm]
    have e (i) := ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hp i))
    simp_rw [← e]
    exact hs.tsum_ofReal_lt_top
  have b : ∀ᵐ x ∂μ, Summable (fun i => F i x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) a.ne] with x hx
    have c := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne)
    simpa only [Real.coe_toNNReal _ (hp _ x)] using c
  refine ⟨b, ⟨?_,?_⟩, hasSum_integral_of_summable_integral_norm hi ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae _ (fun n => (integrable_finsetSum
      (range n) (fun i _ => hi i)).aestronglyMeasurable)
      (b.mono fun _ hx => hx.hasSum.tendsto_sum_nat)
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => tsum_nonneg (fun i => hp i x))]
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) a
    exact b.mono fun x hx => ENNReal.ofReal_tsum_of_nonneg (fun i => hp i x) hx
  · simp_rw [Real.norm_of_nonneg (hp _ _)]
    exact hs

end PD3
