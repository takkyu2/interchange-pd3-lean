module

public import PD3.NormalPhase
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Normal
open scoped BoundedContinuousFunction RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {W W' : Type} [MeasurableSpace W] [MeasurableSpace W']
    {P : Measure W} [IsProbabilityMeasure P] {P' : Measure W'} [IsProbabilityMeasure P']

theorem osc_integral {f : W → ℝ} (a : AEMeasurable f P) :
    (∫ w, osc (f w) ∂P) = Complex.ofReal (∫ w, Real.cos (f w + 0) ∂P) +
      Complex.ofReal (∫ w, Real.cos (f w + -(Real.pi / 2)) ∂P) * Complex.I := by
  have h : (∫ w, osc (f w) ∂P).im = ∫ w, Real.sin (f w) ∂P := by
    simp_rw [← Complex.exp_ofReal_mul_I_im]
    exact (integral_im (osc_int a)).symm
  simp only [add_zero,← sub_eq_add_neg,Real.cos_sub_pi_div_two,← osc_cos a,← h,
    Complex.re_add_im]

omit [FiniteDimensional ℝ E] in
theorem char_split {f : W → E} (a : Measurable f) (t : E) :
    charFun (P.map f) t = Complex.ofReal (∫ w, Real.cos (⟪f w,t⟫ + 0) ∂P) +
      Complex.ofReal (∫ w, Real.cos (⟪f w,t⟫ + -(Real.pi/2)) ∂P) * Complex.I := by
  rw [charFun_apply,integral_map a.aemeasurable (by fun_prop)]
  exact osc_integral (f := fun w => ⟪f w,t⟫) (by fun_prop)

/-- Lévy's theorem, in the real cosine tests used in the coupling. -/
theorem levy_cos {Wn : ℕ → Type} [∀ n, MeasurableSpace (Wn n)]
    {Pn : ∀ n, Measure (Wn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {f : ∀ n, Wn n → E} {g : W' → E}
    (a : ∀ n, Measurable (f n)) (b : Measurable g)
    (h : ∀ (t : E) (β : ℝ),
      Tendsto (fun n => ∫ w, Real.cos (⟪f n w,t⟫ + β) ∂Pn n) atTop
        (𝓝 (∫ w, Real.cos (⟪g w,t⟫ + β) ∂P'))) (φ : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, φ (f n w) ∂Pn n) atTop (𝓝 (∫ w, φ (g w) ∂P')) := by
  have y : TendstoInDistribution f atTop g Pn P' := by
    refine TendstoInDistribution.of_tendsto_charFun (fun n => (a n).aemeasurable)
      b.aemeasurable fun t => ?_
    simp_rw [char_split (a _),char_split b]
    exact ((h t 0).ofReal).add (((h t (-(Real.pi/2))).ofReal).mul_const Complex.I)
  have q := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp y.tendsto φ
  simpa only [ProbabilityMeasure.coe_mk,
    integral_map (a _).aemeasurable φ.continuous.aestronglyMeasurable,
    integral_map b.aemeasurable φ.continuous.aestronglyMeasurable] using q

end Normal

end PD3
