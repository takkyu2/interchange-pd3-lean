module

public import PD3.LimitLaw
public import PD3.UniformBias

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

def weighted (K : ℝ) (f : unitInterval → ℝ) (z : Sticks × Noise) (i : ℕ) :=
  wSq K z i * f (part i z.1)

theorem weighted_term {K : ℝ} (hK : 0 ≤ K) {f : unitInterval → ℝ} (hf : Measurable f)
    (hb : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    Integrable (fun z => weighted K f z i) target ∧
    (∫ z, weighted K f z i ∂target) = K * ∫ u, pd u i * ((1-pd u i) * f (part i u)) ∂sticks := by
  have b := (hf.comp (part_meas i))
  rw [← integral_const_mul]
  refine average_target ((wSq_measurable K i).mul (b.comp measurable_fst))
    (fun z => mul_nonneg (wSq_nonneg ..) (hb _).1) ?_
    ((unit_integrable (((measurable_pd_eval i).mul
      ((measurable_const.sub (measurable_pd_eval i)).mul b))) ?_).const_mul K)
  · filter_upwards [pd_mass] with u hu
    refine ⟨(wSq_int K u i).mul_const (f (part i u)),?_⟩
    change (∫ w, wSq K (u,w) i * f (part i u) ∂wiener) = _
    rw [integral_mul_const,wSq_mean hK hu]
    unfold marginal
    ring
  intro u
  have h : pd u i ∈ Set.Icc (0:ℝ) 1 := ⟨pd_nonneg ..,pd_unit ..⟩
  exact bounded_mul h (bounded_mul (bounded_one_sub h) (hb _))

theorem weighted_sum {K : ℝ} (hK : 0 ≤ K) {f : unitInterval → ℝ} (hf : Measurable f)
    (hb : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun i => ∫ z, weighted K f z i ∂target)
      (K * ∫ t : unitInterval, (1-(t:ℝ)) * f t) := by
  have hm : Measurable (fun t : unitInterval => (1-(t:ℝ)) * f t) := by fun_prop
  have h := uniform_size_bias hm (unit_integrable hm fun t =>
    bounded_mul (bounded_one_sub t.property) (hb _))
  exact (h.mul_left K).congr_fun fun i => (weighted_term hK hf hb i).2

theorem weighted_mean {K : ℝ} (hK : 0 ≤ K) {f : unitInterval → ℝ} (hf : Measurable f)
    (hb : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun z => ∑' i, weighted K f z i) target ∧
    (∫ z, (∑' i, weighted K f z i) ∂target) = K * ∫ t : unitInterval, (1-(t:ℝ)) * f t := by
  have h := weighted_sum hK hf hb
  obtain ⟨_,a,b⟩ := positive_sum (fun i => (weighted_term hK hf hb i).1)
    (fun _ _ => mul_nonneg (wSq_nonneg ..) (hb _).1) h.summable
  exact ⟨a,b.unique h⟩

def band (a b : ℝ) (t : unitInterval) : ℝ := if (t:ℝ) ∈ Set.Icc a b then 1 else 0

theorem band_meas (a b : ℝ) : Measurable (band a b) :=
  Measurable.ite (measurableSet_Icc.preimage measurable_subtype_coe)
    measurable_const measurable_const

theorem band_unit (a b : ℝ) (t : unitInterval) : band a b t ∈ Set.Icc (0:ℝ) 1 := by
  unfold band
  split <;> simp

theorem uniform_band {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t : unitInterval, (1-(t:ℝ))*band a b t) = windowFactor a b := by
  let F := (Set.Icc a b).indicator (fun t : ℝ => 1-t)
  have e (t : unitInterval) : (1-(t:ℝ))*band a b t = F t := by
    simp [F,Set.indicator,band,mul_ite]
  simp_rw [e]
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe F]
  change (∫ t in Set.Icc (0:ℝ) 1, (Set.Icc a b).indicator (fun x => 1-x) t) = _
  rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc ha hb),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (intervalIntegrable_const) ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id]
  unfold windowFactor
  simp

theorem target_window {K a b : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Integrable (fun z => ∑' i, weighted K (band a b) z i) target ∧
    (∫ z, (∑' i, weighted K (band a b) z i) ∂target) = K * windowFactor a b := by
  rw [← uniform_band ha hab hb]
  exact weighted_mean hK (band_meas ..) (band_unit a b)

end PD3
