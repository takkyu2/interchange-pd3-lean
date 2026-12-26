module

public import PD3.ConditionalEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open ProbabilityTheory

theorem sum_measurable (K : ℝ) : MeasurableSet {z | Summable (wSq K z)} := by
  exact measurableSet_exists_tendsto (l := atTop)
    (f := fun s : Finset ℕ => fun z => ∑ i ∈ s, wSq K z i)
    (fun s => Finset.measurable_fun_sum s (fun i _ => wSq_measurable K i))

theorem target_summable {K : ℝ} (hK : 0 ≤ K) :
    ∀ᵐ z ∂target, Summable (wSq K z) :=
  (Measure.ae_prod_iff_ae_ae (p := fun z => Summable (wSq K z)) (sum_measurable K)).mpr
    (pd_mass.mono fun _ h => (conditional_first hK h).1)

theorem average_target {F : Sticks × Noise → ℝ} {G : Sticks → ℝ}
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (hc : ∀ᵐ u ∂sticks, Integrable (fun w => F (u,w)) wiener ∧
      (∫ w, F (u,w) ∂wiener) = G u)
    (hi : Integrable G sticks) :
    Integrable F target ∧ (∫ z, F z ∂target) = ∫ u, G u ∂sticks := by
  have e : Integrable F (sticks.prod wiener) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨hc.mono fun _ h => h.1, hi.congr ?_⟩
    filter_upwards [hc] with u hu
    simp_rw [Real.norm_of_nonneg (hp _)]
    exact hu.2.symm
  exact ⟨e,(integral_prod _ e).trans (integral_congr_ae (hc.mono fun _ h => h.2))⟩

theorem target_first {K : ℝ} (hK : 0 ≤ K) :
    Integrable (phiInf K) target ∧ (∫ z, phiInf K z ∂target) = K/2 := by
  have a := power_integrable (by decide : 0 < 2)
  obtain ⟨i,e⟩ := average_target (phiInf_measurable K) (phiInf_nonneg K)
    (G := fun u => K*(1-powerMass 2 u))
    (pd_mass.mono fun _ h => (conditional_first hK h).2)
    (((integrable_const _).sub a).const_mul _)
  refine ⟨i,e.trans ?_⟩
  rw [integral_const_mul,integral_sub (integrable_const _) a, integral_const,
    probReal_univ, one_smul,power_mean (by decide : 0 < 2)]
  push_cast
  ring

theorem target_second {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun z => phiInf K z ^ 2) target ∧
    (∫ z, phiInf K z ^ 2 ∂target) = 13*K^2/24 := by
  have a := power_integrable (by decide : 0 < 3)
  have b : Integrable (fun u => 1 - 4*powerMass 3 u) sticks :=
    (integrable_const _).sub (a.const_mul _)
  obtain ⟨i,e⟩ := average_target ((phiInf_measurable K).pow_const 2) (fun z => sq_nonneg _)
    (G := fun u => K^2 * (1-4*powerMass 3 u+3*powerMass 2 u^2))
    (pd_mass.mono fun _ h => conditional_second hK h)
    ((b.add (power_sq_integrable.const_mul _)).const_mul _)
  refine ⟨i,e.trans ?_⟩
  rw [integral_const_mul,integral_add b (power_sq_integrable.const_mul 3),
    integral_sub (integrable_const _) (a.const_mul 4), integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul,power_mean (by decide : 0 < 3),power_sq_mean]
  push_cast
  ring

theorem target_variance {K : ℝ} (hK : 0 ≤ K) :
    variance (phiInf K) target = 7*K^2/24 := by
  have i := (memLp_two_iff_integrable_sq (phiInf_measurable K).aestronglyMeasurable).mpr
    (target_second hK).1
  rw [variance_eq_sub i, (target_first hK).2]
  change (∫ z, phiInf K z ^ 2 ∂target) - _ = _
  rw [(target_second hK).2]
  ring

/-- Construction, normalization, covariance and moments of the proposed limiting law.
This does not assert convergence of the interchange process. -/
theorem limit_law {K : ℝ} (hK : 0 ≤ K) : LimitLaw K :=
  ⟨pd_probability,wiener_probability,target_probability,pd_measurable,
    pd_mass.mono fun u h => ⟨pd_nonneg u,pd_anti u,h⟩,
    gaussian_description hK,fun θ => limiting_measurable θ K,target_summable hK,
    (target_first hK).1,(target_second hK).1,(target_first hK).2,target_variance hK⟩

end PD3
