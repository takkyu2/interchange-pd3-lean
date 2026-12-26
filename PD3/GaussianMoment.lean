module

public import PD3.Noise
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open ProbabilityTheory
open scoped NNReal

theorem gaussian_four (v : ℝ≥0) :
    (∫ x, x ^ 4 ∂gaussianReal 0 v) = 3 * (v:ℝ)^2 := by
  let f := fun t : ℝ => Real.exp ((v:ℝ) * t ^ 2 / 2)
  have d (t : ℝ) : HasDerivAt f ((v:ℝ) * t * f t) t := by
    convert (((((hasDerivAt_id' t).pow 2).const_mul (v:ℝ)).div_const 2).exp) using 1
    dsimp [f]
    ring
  have d2 (t : ℝ) : HasDerivAt (fun x => (v:ℝ)*x*f x)
      (((v:ℝ) + (v:ℝ)^2*t^2) * f t) t := by
    convert (((hasDerivAt_id' t).const_mul (v:ℝ)).mul (d t)) using 1
    ring
  have d3 (t : ℝ) : HasDerivAt (fun x => ((v:ℝ)+(v:ℝ)^2*x^2)*f x)
      ((3*(v:ℝ)^2*t + (v:ℝ)^3*t^3)*f t) t := by
    convert (((((hasDerivAt_id' t).pow 2).const_mul ((v:ℝ)^2)).const_add
      (v:ℝ)).mul (d t)) using 1
    simp only [Pi.pow_apply]
    push_cast
    ring
  have d4 := ((((hasDerivAt_id' (0:ℝ)).const_mul (3*(v:ℝ)^2)).add
    (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul ((v:ℝ)^3))).mul (d 0)).deriv
  have hg : (∫ x, x ^ 4 ∂gaussianReal 0 v) =
      iteratedDeriv 4 (mgf (fun x => x) (gaussianReal 0 v)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [hg, mgf_fun_id_gaussianReal]
  simp only [zero_mul,zero_add,iteratedDeriv_succ,iteratedDeriv_zero]
  change deriv (deriv (deriv (deriv f))) 0 = _
  rw [funext fun t => (d t).deriv,funext fun t => (d2 t).deriv,funext fun t => (d3 t).deriv]
  simpa [f] using! d4

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {X Y : A → ℝ}

theorem gauss_int_pow (h : HasGaussianLaw X μ) {k : ℕ} (hk : k ≠ 0) :
    Integrable (fun w => X w ^ k) μ := by
  have a := (h.memLp (p := k) (by simp)).integrable_norm_pow hk
  refine a.mono' (h.aemeasurable.pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [norm_pow]

theorem normal_four {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) μ) :
    (∫ w, X w ^ 4 ∂μ) = 3 * (v:ℝ)^2 := by
  exact (h.integral_comp (f := fun x => x ^ 4) (by fun_prop)).trans (gaussian_four _)

theorem centered_four (h : HasGaussianLaw X μ) (h0 : (∫ w, X w ∂μ) = 0) :
    (∫ w, X w ^ 4 ∂μ) = 3 * (variance X μ)^2 := by
  have q := h.map_eq_gaussianReal
  rw [h0] at q
  have k := normal_four (X := X) ⟨h.aemeasurable,q⟩
  rwa [Real.coe_toNNReal _ (variance_nonneg ..)] at k

theorem centered_two (h : HasGaussianLaw X μ) (h0 : (∫ w, X w ∂μ) = 0) :
    (∫ w, X w ^ 2 ∂μ) = variance X μ := by
  simp only [variance_eq_integral h.aemeasurable,h0,sub_zero]

/-- Fourth joint moment obtained by polarization, including singular Gaussian laws. -/
theorem gaussian_mixed (h : HasGaussianLaw (fun w => (X w,Y w)) μ)
    (hx : (∫ w, X w ∂μ) = 0) (hy : (∫ w, Y w ∂μ) = 0) :
    Integrable (fun w => X w ^ 2 * Y w ^ 2) μ ∧
    (∫ w, X w ^ 2 * Y w ^ 2 ∂μ) =
      variance X μ * variance Y μ + 2 * covariance X Y μ ^ 2 := by
  have := h.isProbabilityMeasure
  have x := gauss_int_pow h.fst (by decide : 4 ≠ 0)
  have y := gauss_int_pow h.snd (by decide : 4 ≠ 0)
  have a := gauss_int_pow h.add (by decide : 4 ≠ 0)
  have b := gauss_int_pow h.sub (by decide : 4 ≠ 0)
  have ha : (∫ w, (X+Y) w ∂μ) = 0 := by
    rw [integral_add' h.fst.integrable h.snd.integrable,hx,hy,add_zero]
  have hb : (∫ w, (X-Y) w ∂μ) = 0 := by
    rw [integral_sub' h.fst.integrable h.snd.integrable,hx,hy,sub_zero]
  have e : (fun w => X w ^ 2 * Y w ^ 2) =
      fun w => (((X+Y) w ^ 4 + (X-Y) w ^ 4) - 2*(X w ^ 4 + Y w ^ 4)) / 12 := by
    ext w
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [e]
  refine ⟨((a.add b).sub ((x.add y).const_mul 2)).div_const 12, ?_⟩
  rw [integral_div,integral_sub (f := fun w => (X+Y) w ^ 4 + (X-Y) w ^ 4)
    (g := fun w => 2*(X w ^ 4 + Y w ^ 4)) (a.add b) ((x.add y).const_mul 2),
    integral_add a b,integral_const_mul,integral_add x y,
    centered_four h.add ha, centered_four h.sub hb, centered_four h.fst hx,
    centered_four h.snd hy, variance_add h.fst.memLp_two h.snd.memLp_two,
    variance_sub h.fst.memLp_two h.snd.memLp_two]
  ring

end PD3
