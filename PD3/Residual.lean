module

public import PD3.PrefixEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

def loss (s : ℝ) (n k : ℕ) (ω : Ω) := Phi s n ω ^ 2 - cutEnergy s n k ω ^ 2

theorem loss_int {s : ℝ} (hs : 0 < s) (n k : ℕ) : Integrable (loss s n k) (law 3 s) :=
  (Phi_moments hs n 2).sub (cutEnergy_moments s n k 2)

theorem loss_squares (s : ℝ) (n k : ℕ) (ω : Ω) :
    (Phi s n ω - cutEnergy s n k ω)^2 ≤ loss s n k ω := by
  unfold loss
  nlinarith [mul_nonneg (cutEnergy_bounds s n k ω).1 (sub_nonneg.mpr (cutEnergy_le s n k ω))]

theorem loss_nonneg (s : ℝ) (n k : ℕ) (ω : Ω) : 0 ≤ loss s n k ω :=
  (sq_nonneg _).trans (loss_squares ..)

theorem CutLimit.loss_small {s K : ℝ} (h : CutLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (∫ ω, loss s n k ω ∂law 3 s) < ε := by
  filter_upwards [(cutInf_second hK).eventually
    (lt_mem_nhds (show 13*K^2/24 - ε < 13*K^2/24 by linarith))] with k hk
  have a := (h.second_moment hs hK hu).sub (h k (show Continuous (fun x : ℝ => x^2) by fun_prop))
  have b := a.eventually (gt_mem_nhds (sub_lt_comm.mp hk))
  filter_upwards [b] with n hn
  unfold loss
  rw [integral_sub (Phi_moments hs n 2) (cutEnergy_moments s n k 2)]
  exact hn

theorem CutLimit.tail {s K : ℝ} (h : CutLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) : WindingTail s := by
  intro ε hε
  filter_upwards [h.loss_small hs hK hu hε] with k hk
  filter_upwards [hk] with n hn
  refine lt_of_le_of_lt (integral_mono (windTail_moments hs n k 2) (loss_int hs n k)
    (fun ω => ?_)) hn
  exact (pow_le_pow_left₀ (windTail_bounds s n k ω).1
    (sub_le_sub_left (min_le_left _ _) (Phi s n ω)) 2).trans (loss_squares ..)

theorem large_bound {s R : ℝ} (hs : 0 < s) (n k : ℕ) (hR : 2*(k:ℝ) ≤ R) :
    (∫ ω in {ω | R < Phi s n ω}, Phi s n ω ^ 2 ∂law 3 s) ≤
      2 * ∫ ω, loss s n k ω ∂law 3 s := by
  have hm : MeasurableSet {ω | R < Phi s n ω} := measurableSet_lt measurable_const
    (measurable_Phi ..)
  rw [← integral_indicator hm,← integral_const_mul]
  apply integral_mono ((Phi_moments hs n 2).indicator hm) ((loss_int hs n k).const_mul 2)
  intro ω
  by_cases ht : R < Phi s n ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | R < Phi s n ω} from ht)]
    have hq := cutEnergy_bounds s n k ω
    have hb := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hq.1)
      (show 2 * cutEnergy s n k ω ≤ Phi s n ω by linarith [hq.2]) 2
    unfold loss
    nlinarith [sq_nonneg (cutEnergy s n k ω)]
  rw [Set.indicator_of_notMem (show ω ∉ {ω | R < Phi s n ω} from ht)]
  exact mul_nonneg (by norm_num) (loss_nonneg ..)

theorem tail_fixed {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Tendsto (fun R : ℝ => ∫ ω in {ω | R < Phi s n ω}, Phi s n ω ^ 2 ∂law 3 s) atTop
      (𝓝 0) := by
  let S := fun R : ℝ => {ω | R < Phi s n ω}
  have a (R) : MeasurableSet (S R) :=
    measurableSet_lt measurable_const (measurable_Phi ..)
  have b : Antitone S := fun _ _ h _ h' => lt_of_le_of_lt h h'
  have e : (⋂ R, S R) = ∅ := by
    ext ω
    simp only [Set.mem_iInter,Set.notMem_empty,iff_false]
    exact fun h => (lt_irrefl (Phi s n ω) (h (Phi s n ω)))
  have h := tendsto_setIntegral_of_antitone a b
    (f := fun ω => Phi s n ω ^ 2) (μ := law 3 s) ⟨0,(Phi_moments hs n 2).integrableOn⟩
  rw [e,setIntegral_empty] at h
  exact h

theorem CutLimit.squareUI {s K : ℝ} (h : CutLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) : SquareUI s := by
  intro ε hε
  obtain ⟨k,hk⟩ := (h.loss_small hs hK hu (half_pos hε)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp hk
  have a : ∀ᶠ R : ℝ in atTop, ∀ n ∈ range N,
      (∫ ω in {ω | R < Phi s n ω}, Phi s n ω ^ 2 ∂law 3 s) < ε :=
    (eventually_all_finset _).mpr fun n _ => (tail_fixed hs n).eventually (gt_mem_nhds hε)
  obtain ⟨R,hR,b⟩ := ((eventually_gt_atTop (2*(k:ℝ))).and a).exists
  refine ⟨R,lt_of_le_of_lt (by positivity) hR,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact b _ (mem_range.mpr hn)
  exact (large_bound hs n k hR.le).trans_lt (by linarith [hN n hn])

theorem cut_error_int {s : ℝ} (hs : 0 < s) (n k : ℕ) :
    Integrable (fun ω => Phi s n ω - cutEnergy s n k ω) (law 3 s) :=
  (Phi_integrable hs n).sub (cutEnergy_int s n k)

theorem CutLimit.cut_error {s K : ℝ} (h : CutLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (∫ ω, Phi s n ω - cutEnergy s n k ω ∂law 3 s) < ε := by
  filter_upwards [h.loss_small hs hK hu (pow_pos hε 2)] with k hk
  filter_upwards [hk] with n hn
  have a : (∫ ω, (2*ε)*(Phi s n ω - cutEnergy s n k ω) ∂law 3 s) ≤
      (∫ ω, loss s n k ω + ε^2 ∂law 3 s) := by
    refine integral_mono ((cut_error_int hs n k).const_mul _) ((loss_int hs n k).add
      (integrable_const _)) fun ω => ?_
    dsimp only
    nlinarith [loss_squares s n k ω, sq_nonneg (Phi s n ω - cutEnergy s n k ω - ε)]
  rw [integral_const_mul,integral_add (loss_int hs n k) (integrable_const _),integral_const,
    probReal_univ,one_smul] at a
  exact lt_of_mul_lt_mul_left (a.trans_lt (by nlinarith : _ < 2*ε*ε)) (by positivity)

theorem RankedEnds.loss_small {s K : ℝ} (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (∫ ω, loss s n k ω ∂law 3 s) < ε :=
  h.cuts.loss_small hs hK hu hε

theorem RankedEnds.tail {s K : ℝ} (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) : WindingTail s :=
  h.cuts.tail hs hK hu

theorem RankedEnds.squareUI {s K : ℝ} (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) : SquareUI s :=
  h.cuts.squareUI hs hK hu

theorem RankedEnds.cut_error {s K : ℝ} (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (13*K^2/24) 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (∫ ω, Phi s n ω - cutEnergy s n k ω ∂law 3 s) < ε :=
  h.cuts.cut_error hs hK hu hε

end PD3
