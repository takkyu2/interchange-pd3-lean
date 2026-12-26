module

public import PD3.SizeBias
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

theorem unit_moment_unique {μ ν : Measure unitInterval}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ k : ℕ, (∫ x, (x:ℝ)^k ∂μ) = ∫ x, (x:ℝ)^k ∂ν) : μ = ν := by
  have hi (ρ : Measure unitInterval) [IsProbabilityMeasure ρ] (p : Polynomial ℝ) :
      Integrable (fun x : unitInterval => p.eval (x:ℝ)) ρ :=
    (p.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e (p : Polynomial ℝ) :
      (∫ x, p.eval (x:ℝ) ∂μ) = ∫ x, p.eval (x:ℝ) ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add]
      rw [integral_add (hi μ p) (hi μ q), integral_add (hi ν p) (hi ν q),hp,hq]
    | monomial k a =>
      simp_rw [Polynomial.eval_monomial, integral_const_mul,h k]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  suffices a : ∀ ε : ℝ, 0 < ε → |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ ε by
    by_contra hne
    obtain ⟨ε,hε,b⟩ := exists_between (abs_pos.mpr (sub_ne_zero.mpr hne))
    exact b.not_ge (a ε hε)
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap
    (ε/2) (half_pos hε)
  have b (ρ : Measure unitInterval) [IsProbabilityMeasure ρ] :
      |(∫ x, p.eval (x:ℝ) ∂ρ) - ∫ x, f x ∂ρ| ≤ ε/2 := by
    rw [← integral_sub (hi ρ p) (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),← Real.norm_eq_abs]
    have ht : ∀ᵐ x : unitInterval ∂ρ, ‖p.eval (x:ℝ) - f x‖ ≤ ε/2 :=
      Eventually.of_forall fun x =>
        ((p.toContinuousMapOn unitInterval - f.toContinuousMap).norm_coe_le_norm x).trans hp.le
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const ht
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (b μ)).1, (abs_le.mp (b μ)).2,
    (abs_le.mp (b ν)).1, (abs_le.mp (b ν)).2, e p]

/-- A stick chosen with probability proportional to its length is uniform, even after ranking. -/
theorem sizeBias_eq : sizeBias = volume :=
  unit_moment_unique fun k => (sizeBias_moment k).trans (uniform_pow k).symm

theorem uniform_size_bias {f : unitInterval → ℝ} (hm : Measurable f) (hi : Integrable f) :
    HasSum (fun i => ∫ u, pd u i * f (part i u) ∂sticks) (∫ t, f t) := by
  have h := sizeBias_sum hm
  rw [sizeBias_eq] at h
  exact h hi

end PD3
