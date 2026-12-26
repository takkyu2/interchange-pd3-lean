module

public import PD3.PrefixTest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open ProbabilityTheory
open scoped BoundedContinuousFunction

def cutEnergy (s : ℝ) (n k : ℕ) (ω : Ω) :=
  clipSum k (fun i => terminal s n ω i 0 ^ 2)

def cutInf (K : ℝ) (k : ℕ) (z : Sticks × Noise) := clipSum k (wSq K z)

theorem unit_cut (s : ℝ) (n k : ℕ) :
    prefixCost s n k (fun _ => 1) = cutEnergy s n k := by
  ext
  simp [cutEnergy,prefixCost,clipSum,rankCost]

theorem unit_cutInf (K θ : ℝ) (k : ℕ) :
    (fun z => clipSum k (weighted K (scaleFunction θ (fun _ => 1)) z)) = cutInf K k := by
  ext
  simp [cutInf,clipSum,weighted,scaleFunction]

theorem RankedEnds.cut {s K : ℝ} (h : RankedEnds s K) (k : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n => ∫ ω, g (cutEnergy s n k ω) ∂law 3 s) atTop
      (𝓝 (∫ z, g (cutInf K k z) ∂target)) := by
  have a := h.prefix k continuous_const (fun _ => zero_le_one) hg
  simp_rw [unit_cut] at a
  simpa only [weighted,scaleFunction,mul_one,clipSum,cutInf] using a

theorem cutEnergy_meas (s : ℝ) (n k : ℕ) : Measurable (cutEnergy s n k) := by
  rw [← unit_cut]
  exact prefixCost_meas _ _ _ measurable_const

theorem cutInf_meas (K : ℝ) (k : ℕ) : Measurable (cutInf K k) :=
  (Finset.measurable_fun_sum _ fun i _ => wSq_measurable K i).min measurable_const

theorem cutEnergy_bounds (s : ℝ) (n k : ℕ) (ω : Ω) :
    cutEnergy s n k ω ∈ Set.Icc (0:ℝ) k :=
  clipSum_bounds (fun _ => sq_nonneg _) _

theorem cutEnergy_le (s : ℝ) (n k : ℕ) (ω : Ω) :
    cutEnergy s n k ω ≤ Phi s n ω :=
  (min_le_left ..).trans (sub_nonneg.mp (windTail_bounds s n k ω).1)

theorem cutEnergy_moments (s : ℝ) (n k m : ℕ) :
    Integrable (fun ω => cutEnergy s n k ω ^ m) (law 3 s) := by
  refine (integrable_const ((k:ℝ)^m)).mono' ((cutEnergy_meas s n k).pow_const m).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  obtain ⟨a,b⟩ := cutEnergy_bounds s n k ω
  rw [Real.norm_of_nonneg (pow_nonneg a _)]
  exact pow_le_pow_left₀ a b m

theorem cutEnergy_int (s : ℝ) (n k : ℕ) : Integrable (cutEnergy s n k) (law 3 s) := by
  simpa using cutEnergy_moments s n k 1

theorem cutInf_tendsto {K : ℝ} (hK : 0 ≤ K) :
    ∀ᵐ z ∂target, Tendsto (fun k => cutInf K k z) atTop (𝓝 (phiInf K z)) :=
  (target_summable hK).mono fun _ h => clipSum_tendsto h

theorem cutInf_mean_pow {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (hi : Integrable (fun z => phiInf K z ^ m) target) :
    Tendsto (fun k => ∫ z, cutInf K k z ^ m ∂target) atTop
      (𝓝 (∫ z, phiInf K z ^ m ∂target)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun k =>
    ((cutInf_meas K k).pow_const m).aestronglyMeasurable) hi ?_
      ((cutInf_tendsto hK).mono fun z h => h.pow m)
  intro k
  filter_upwards [target_summable hK] with z hz
  have a : 0 ≤ cutInf K k z := (clipSum_bounds (wSq_nonneg K z) k).1
  rw [Real.norm_of_nonneg (pow_nonneg a _)]
  exact pow_le_pow_left₀ a (clipSum_le hz (wSq_nonneg K z) k) _

theorem cutInf_first {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun k => ∫ z, cutInf K k z ∂target) atTop (𝓝 (K/2)) := by
  rw [← (target_first hK).2]
  simpa using cutInf_mean_pow hK (m := 1) (by simpa using (target_first hK).1)

theorem cutInf_second {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun k => ∫ z, cutInf K k z ^ 2 ∂target) atTop (𝓝 (13*K^2/24)) := by
  rw [← (target_second hK).2]
  exact cutInf_mean_pow hK (target_second hK).1

theorem cutInf_bounded {K : ℝ} (hK : 0 ≤ K) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun k => ∫ z, g (cutInf K k z) ∂target) atTop
      (𝓝 (∫ z, g (phiInf K z) ∂target)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun k =>
    (g.continuous.measurable.comp (cutInf_meas K k)).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun z => g.norm_coe_le_norm _) ?_
  exact (cutInf_tendsto hK).mono fun z hz => (g.continuous.tendsto _).comp hz

/-- Upper bounds stated by eventual inequalities need no a priori boundedness. -/
def MomentUpper (s v : ℝ) (m : ℕ) : Prop :=
  ∀ b : ℝ, v < b → ∀ᶠ n : ℕ in atTop, (∫ ω, Phi s n ω ^ m ∂law 3 s) < b

/-- Only one scalar component, finitely many ranks, and a bounded energy cut
are needed to transfer the second moment and prove uniform integrability. -/
def CutLimit (s K : ℝ) : Prop :=
  ∀ k : ℕ, ∀ {g : ℝ → ℝ}, Continuous g →
    Tendsto (fun n => ∫ ω, g (cutEnergy s n k ω) ∂law 3 s) atTop
      (𝓝 (∫ z, g (cutInf K k z) ∂target))

theorem RankedEnds.cuts {s K : ℝ} (h : RankedEnds s K) : CutLimit s K :=
  fun k _ => h.cut k

theorem CutLimit.lower_moment {s K : ℝ} (h : CutLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    {m : ℕ} (hi : Integrable (fun z => phiInf K z ^ m) target)
    {b : ℝ} (hb : b < ∫ z, phiInf K z ^ m ∂target) :
    ∀ᶠ n : ℕ in atTop, b < ∫ ω, Phi s n ω ^ m ∂law 3 s := by
  obtain ⟨k,hk⟩ := ((cutInf_mean_pow hK hi).eventually (lt_mem_nhds hb)).exists
  filter_upwards [(h k (continuous_id'.pow m)).eventually (lt_mem_nhds hk)] with n hn
  exact lt_of_lt_of_le hn (integral_mono (cutEnergy_moments s n k m) (Phi_moments hs n m)
    (fun ω => pow_le_pow_left₀ (cutEnergy_bounds s n k ω).1 (cutEnergy_le s n k ω) m))

theorem CutLimit.second_moment {s K : ℝ} (h : CutLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) :
    Tendsto (fun n => ∫ ω, Phi s n ω ^ 2 ∂law 3 s) atTop (𝓝 (13*K^2/24)) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => h.lower_moment hs hK (target_second hK).1 ?_,hu⟩
  rwa [(target_second hK).2]

theorem RankedEnds.lower_moment {s K : ℝ} (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    {m : ℕ} (hi : Integrable (fun z => phiInf K z ^ m) target)
    {b : ℝ} (hb : b < ∫ z, phiInf K z ^ m ∂target) :
    ∀ᶠ n : ℕ in atTop, b < ∫ ω, Phi s n ω ^ m ∂law 3 s :=
  h.cuts.lower_moment hs hK hi hb

theorem RankedEnds.second_moment {s K : ℝ} (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) :
    Tendsto (fun n => ∫ ω, Phi s n ω ^ 2 ∂law 3 s) atTop (𝓝 (13*K^2/24)) :=
  h.cuts.second_moment hs hK hu

end PD3
