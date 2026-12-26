module

public import PD3.TargetMeas

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Normal
open ProbabilityTheory
variable {T W J : Type} [Fintype J] [MeasurableSpace W] {P : Measure W}
  {Y : W → ℝ} {X : T → W → ℝ}

def osc (r : ℝ) := Complex.exp ((r:ℂ) * Complex.I)

theorem osc_re (r : ℝ) : (osc r).re = Real.cos r :=
  Complex.exp_ofReal_mul_I_re r

theorem osc_norm (r : ℝ) : ‖osc r‖ = 1 := Complex.norm_exp_ofReal_mul_I r

theorem osc_add (u v : ℝ) : osc (u+v) = osc u * osc v := by
  rw [osc,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

theorem osc_int [IsFiniteMeasure P] (h : AEMeasurable Y P) :
    Integrable (fun w => osc (Y w)) P := by
  have a : Continuous osc := by unfold osc; fun_prop
  exact (integrable_const (1:ℝ)).mono' (a.measurable.comp_aemeasurable h).aestronglyMeasurable
    (ae_of_all _ fun _ => (osc_norm _).le)

theorem osc_cos [IsFiniteMeasure P] (h : AEMeasurable Y P) :
    (∫ w, osc (Y w) ∂P).re = ∫ w, Real.cos (Y w) ∂P := by
  simp_rw [← osc_re]
  exact (integral_re (osc_int h)).symm

theorem osc_normal (h : HasGaussianLaw Y P) (z : (∫ w, Y w ∂P) = 0) :
    (∫ w, osc (Y w) ∂P) = (Real.exp (-(variance Y P)/2):ℂ) := by
  have t := h.charFun_map_eq 1
  rw [charFun_apply_real,integral_map h.aemeasurable (by fun_prop)] at t
  simpa [osc,real_inner_comm,z,Complex.ofReal_exp,neg_div] using t

theorem cos_normal (h : HasGaussianLaw Y P) (z : (∫ w, Y w ∂P) = 0) (b : ℝ) :
    (∫ w, Real.cos (Y w+b) ∂P) = Real.exp (-(variance Y P)/2) * Real.cos b := by
  let _ := h.isProbabilityMeasure
  rw [← osc_cos (h.aemeasurable.add_const b)]
  simp_rw [osc_add]
  rw [integral_mul_const,osc_normal h z,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,osc_re]

theorem process_phase (h : IsGaussianProcess X P) (z : ∀ t, (∫ w, X t w ∂P) = 0)
    (f : J → T) (c : J → ℝ) (b : ℝ) :
    (∫ w, Real.cos ((∑ i, c i * X (f i) w) + b) ∂P) =
      Real.exp (-(∑ i, ∑ j, c i * (c j * covariance (X (f i)) (X (f j)) P))/2) * Real.cos b := by
  let _ := h.isProbabilityMeasure
  have a := (h.comp_right f).smul c
  have y (i : J) : HasGaussianLaw (fun w => c i * X (f i) w) P := a.hasGaussianLaw_eval i
  have t : HasGaussianLaw (fun w => ∑ i, c i * X (f i) w) P := a.hasGaussianLaw_fun_sum
  have p : (∫ w, ∑ i, c i * X (f i) w ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (y i).integrable)]
    simp only [integral_const_mul,z,mul_zero,sum_const_zero]
  rw [cos_normal t p]
  rw [variance_fun_sum (X := fun i w => c i * X (f i) w) (fun i => (y i).memLp_two)]
  simp only [covariance_const_mul_left]
  simp only [covariance_const_mul_right]

end Normal

end PD3
