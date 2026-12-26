module

public import PD3.Residual
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open scoped NNReal BoundedContinuousFunction
open ProbabilityTheory

theorem approx_limit {a b : ℕ → ℝ} {c : ℕ → ℕ → ℝ} {v : ℝ}
    (hb : Tendsto b atTop (𝓝 v)) (hc : ∀ k, Tendsto (c k) atTop (𝓝 (b k)))
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ n in atTop, dist (a n) (c k n) < ε) :
    Tendsto a atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ep : 0 < ε/3 := by positivity
  obtain ⟨k,hk,he⟩ := ((Metric.tendsto_nhds.mp hb _ ep).and (ha _ ep)).exists
  filter_upwards [he, Metric.tendsto_nhds.mp (hc k) _ ep] with n hn hc'
  exact (dist_triangle4 (a n) (c k n) (b k) v).trans_lt (by linarith)

theorem lip_integrable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {X : A → ℝ} (hi : Integrable X μ) {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g) :
    Integrable (fun x => g (X x)) μ := by
  refine ((hi.norm.const_mul (L:ℝ)).add (integrable_const ‖g 0‖)).mono'
    (hg.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have a := hg.dist_le_mul (X x) 0
  rw [dist_zero_right,dist_eq_norm_sub] at a
  exact (norm_le_norm_sub_add (g (X x)) (g 0)).trans (add_le_add a le_rfl)

variable {s K : ℝ}

theorem lip_bound (hs : 0 < s) {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g) (n k : ℕ) :
    dist (∫ ω, g (Phi s n ω) ∂law 3 s) (∫ ω, g (cutEnergy s n k ω) ∂law 3 s) ≤
      (L:ℝ) * ∫ ω, Phi s n ω - cutEnergy s n k ω ∂law 3 s := by
  rw [Real.dist_eq,← integral_sub (lip_integrable (Phi_integrable hs n) hg)
    (lip_integrable (cutEnergy_int s n k) hg),← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun ω => abs_nonneg _) ((cut_error_int hs n k).const_mul _)
    (Eventually.of_forall fun ω => ?_))
  have e := hg.dist_le_mul (Phi s n ω) (cutEnergy s n k ω)
  rwa [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (cutEnergy_le s n k ω))] at e

theorem CutLimit.lip {L : ℝ≥0} {g : ℝ → ℝ} {v : ℝ}
    (h : CutLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) (hg : LipschitzWith L g)
    (ht : Tendsto (fun k => ∫ z, g (cutInf K k z) ∂target) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ ω, g (Phi s n ω) ∂law 3 s) atTop (𝓝 v) := by
  refine approx_limit ht (fun k => h k hg.continuous) ?_
  intro ε hε
  filter_upwards [h.cut_error hs hK hu
    (by positivity : 0 < ε/((L:ℝ)+1))] with k hk
  filter_upwards [hk] with n hn
  refine (lip_bound hs hg n k).trans_lt ?_
  have a := (lt_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp hn
  have b : (0:ℝ) ≤ ∫ ω, Phi s n ω - cutEnergy s n k ω ∂law 3 s :=
    integral_nonneg fun ω => sub_nonneg.mpr (cutEnergy_le ..)
  nlinarith

set_option maxHeartbeats 800000 in
theorem CutLimit.first_moment (h : CutLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) :
    Tendsto (fun n => ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 (K/2)) :=
  h.lip (g := fun t => t) (L := 1) hs hK hu LipschitzWith.id (cutInf_first hK)

set_option maxHeartbeats 800000 in
theorem CutLimit.weak_phi (h : CutLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (Phi s n ω) ∂law 3 s) atTop
      (𝓝 (∫ z, g (phiInf K z) ∂target)) := by
  let μ : ℕ → ProbabilityMeasure ℝ := fun n => (⟨(law 3 s).map (Phi s n),
    (Measure.isProbabilityMeasure_map_iff (measurable_Phi s n).aemeasurable).mpr
      inferInstance⟩ : ProbabilityMeasure ℝ)
  let ν : ProbabilityMeasure ℝ := ⟨target.map (phiInf K),
    (Measure.isProbabilityMeasure_map_iff (phiInf_measurable K).aemeasurable).mpr inferInstance⟩
  have e (f : ℝ → ℝ) (hf : Continuous f) (n) :
      (∫ x, f x ∂(μ n : Measure ℝ)) = ∫ ω, f (Phi s n ω) ∂law 3 s :=
    integral_map (measurable_Phi s n).aemeasurable hf.aestronglyMeasurable
  have d (f : ℝ → ℝ) (hf : Continuous f) :
      (∫ x, f x ∂(ν : Measure ℝ)) = ∫ z, f (phiInf K z) ∂target :=
    integral_map (phiInf_measurable K).aemeasurable hf.aestronglyMeasurable
  have a : Tendsto μ atTop (𝓝 ν) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f ⟨C,hC⟩ ⟨L,hL⟩
    simp_rw [e f hL.continuous,d f hL.continuous]
    exact h.lip hs hK hu hL (cutInf_bounded hK
      (BoundedContinuousFunction.mkOfBound ⟨f,hL.continuous⟩ C hC))
  have b := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp a g
  simp_rw [e g g.continuous,d g g.continuous] at b
  exact b

theorem CutLimit.winding (h : CutLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) : WindingLimit s K := by
  refine ⟨h.tail hs hK hu, h.squareUI hs hK hu, h.weak_phi hs hK hu, h.first_moment hs hK hu,?_⟩
  have a := (h.second_moment hs hK hu).sub ((h.first_moment hs hK hu).pow 2)
  rw [show 13*K^2/24 - (K/2)^2 = 7*K^2/24 by ring] at a
  exact a.congr' (Eventually.of_forall fun n => (variance_eq_sub
    ((memLp_two_iff_integrable_sq (measurable_Phi s n).aestronglyMeasurable).mpr
      (Phi_moments hs n 2))).symm)

theorem RankedEnds.lip {L : ℝ≥0} {g : ℝ → ℝ} {v : ℝ}
    (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) (hg : LipschitzWith L g)
    (ht : Tendsto (fun k => ∫ z, g (cutInf K k z) ∂target) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ ω, g (Phi s n ω) ∂law 3 s) atTop (𝓝 v) :=
  h.cuts.lip hs hK hu hg ht

theorem RankedEnds.first_moment (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) :
    Tendsto (fun n => ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 (K/2)) :=
  h.cuts.first_moment hs hK hu

theorem RankedEnds.weak_phi (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (Phi s n ω) ∂law 3 s) atTop
      (𝓝 (∫ z, g (phiInf K z) ∂target)) :=
  h.cuts.weak_phi hs hK hu g

theorem RankedEnds.winding (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) : WindingLimit s K :=
  h.cuts.winding hs hK hu

end PD3
