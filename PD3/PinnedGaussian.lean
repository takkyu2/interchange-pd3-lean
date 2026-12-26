module

public import PD3.JointConditional
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

namespace Together
namespace Pinned

variable {s θ K : ℝ} {p : ℕ → ℝ} {μ : Measure All}

abbrev Index := ℕ × unitInterval × Fin 3
abbrev EndIndex := ℕ × Fin 3

def residual (x : All) (i : ℕ) : Trajectory where
  toFun u d := x i u d - (u:ℝ) * x i 1 d
  continuous_toFun := by
    apply continuous_pi
    intro d
    fun_prop

def endpoints (x : All) (i : ℕ) := x i 1

def value (a : Index) (x : All) := residual x a.1 a.2.1 a.2.2

def endValue (a : EndIndex) (x : All) := endpoints x a.1 a.2

theorem value_eq (i : ℕ) (u : unitInterval) (d : Fin 3) :
    value (i,u,d) = fun x => coord i u d x - (u:ℝ) * coord i 1 d x := rfl

theorem residual_meas : Measurable residual := by
  refine Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    Measurable.of_eval fun d => ?_
  exact (coord_meas i u d).sub (measurable_const.mul (coord_meas i 1 d))

theorem endpoints_meas : Measurable endpoints :=
  Measurable.of_eval fun i => Measurable.of_eval fun d => coord_meas i 1 d

theorem joint_gaussian (g : IsGaussianProcess process μ) :
    IsGaussianProcess (Sum.elim value endValue) μ := by
  apply g.of_isGaussianProcess
  rintro (⟨i,u,d⟩|⟨i,d⟩)
  · refine ⟨{(i,u,d),(i,1,d)},
      { toFun := fun x => x ⟨(i,u,d),by simp⟩ - (u:ℝ) * x ⟨(i,1,d),by simp⟩
        map_add' := by intros; simp; ring
        map_smul' := by intros; simp; ring },?_⟩
    intro x
    rfl
  · refine ⟨{(i,1,d)},ContinuousLinearMap.proj ⟨(i,1,d),by simp⟩,?_⟩
    intro x
    rfl

theorem value_law (g : IsGaussianProcess process μ) : IsGaussianProcess value μ :=
  (joint_gaussian g).comp_right Sum.inl

theorem coordinate_L2 (a : Centered K p μ) (i : ℕ) (u : unitInterval) (d : Fin 3) :
    MemLp (coord i u d) 2 μ :=
  (a.1.hasGaussianLaw_eval (i,u,d)).memLp_two

theorem value_mean (a : Centered K p μ) (i : ℕ) (u : unitInterval) (d : Fin 3) :
    (∫ x, value (i,u,d) x ∂μ) = 0 := by
  have := a.1.isProbabilityMeasure
  rw [value_eq, integral_sub ((coordinate_L2 a i u d).integrable one_le_two)
    (((coordinate_L2 a i 1 d).integrable one_le_two).const_mul _), integral_const_mul,
    a.2.1, a.2.1, mul_zero, sub_zero]

theorem orthogonal (a : Centered K p μ) (i j : ℕ) (u : unitInterval) (d e : Fin 3) :
    covariance (value (i,u,d)) (coord j 1 e) μ = 0 := by
  have := a.1.isProbabilityMeasure
  rw [value_eq, covariance_fun_sub_left (coordinate_L2 a i u d)
    ((coordinate_L2 a i 1 d).const_mul _) (coordinate_L2 a j 1 e),
    covariance_const_mul_left, a.2.2.1, a.2.2.1]
  simp only [cov,show ((1 : unitInterval) : ℝ) = 1 from rfl, min_eq_left u.property.2, min_self]
  split_ifs <;> ring

theorem pin_cov (a : Centered K p μ) (i j : ℕ) (u v : unitInterval) (d e : Fin 3) :
    covariance (value (i,u,d)) (value (j,v,e)) μ =
      if i = j ∧ d = e then K * p i * (min (u:ℝ) (v:ℝ) - (u:ℝ)*v) else 0 := by
  have := a.1.isProbabilityMeasure
  have m := ((value_law a.1).hasGaussianLaw_eval (i,u,d)).memLp_two
  rw [value_eq j, covariance_fun_sub_right m (coordinate_L2 a j v e)
    ((coordinate_L2 a j 1 e).const_mul _),
    covariance_const_mul_right, orthogonal a, mul_zero, sub_zero,
    value_eq, covariance_fun_sub_left (coordinate_L2 a i u d)
    ((coordinate_L2 a i 1 d).const_mul _) (coordinate_L2 a j v e),
    covariance_const_mul_left, a.2.2.1, a.2.2.1]
  simp only [cov,show ((1 : unitInterval) : ℝ) = 1 from rfl, min_eq_right v.property.2]
  by_cases b : i = j <;> by_cases h : d = e <;> simp [b,h] <;> ring

theorem end_independence (a : Centered K p μ) :
    IndepFun (fun x t => value t x) (fun x t => endValue t x) μ := by
  apply (joint_gaussian a.1).indepFun_of_covariance_eq_zero
  · exact (value_law a.1).aemeasurable
  · exact fun t => a.1.aemeasurable (t.1,1,t.2)
  rintro ⟨i,u,d⟩ ⟨j,e⟩
  exact orthogonal a ..

theorem rank_independence (a : Centered K p μ) :
    iIndepFun (fun (i : ℕ) x (t : unitInterval × Fin 3) => value (i,t) x) μ := by
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (S := fun _ : ℕ => unitInterval × Fin 3) (X := fun i t => value (i,t))
    ((value_law a.1).comp_right (fun t : Σ _ : ℕ, unitInterval × Fin 3 => (t.1,t.2)))
    (fun i t => (value_law a.1).aemeasurable (i,t)) ?_
  rintro i j h ⟨u,d⟩ ⟨v,e⟩
  simp [pin_cov a,h]

end Pinned
end Together

end PD3
