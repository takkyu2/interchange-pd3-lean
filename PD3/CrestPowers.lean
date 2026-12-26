module

public import PD3.FrozenPower

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Real Pin TraceArc Gap.Wind MeshLift
variable {s : ℝ} {n t j i : ℕ} {x : Loc} {ω : Ω}

def fee (s : ℝ) (n k : ℕ) (ω : Ω) :=
  (128 * (scales n:ℝ)^2)^k *
    ∑ i ∈ range (scales n), sampleCost s (stopping (2^i)) n k ω

theorem total_fee (s : ℝ) (n e : ℕ) (ω : Ω) :
    total s n ω ^ (e+1) ≤ fee s n (e+1) ω := by
  by_cases a : scales n = 0
  · simp [fee,total_eq,a]
  let f (i : ℕ) := sampleCost s (stopping (2^i)) n 1 ω
  obtain ⟨i,hi,u⟩ := exists_max_image (range (scales n)) f
    (nonempty_range_iff.mpr a)
  have g : total s n ω ≤ 128 * (scales n:ℝ)^2 * f i := by
    rw [total_eq]
    have c (j) (hj : j ∈ range (scales n)) :
        spaceAvg s n (2^j-1) (2^j) ω / (2:ℝ)^j ≤ 32*f i := by
      have h := frozen_sample s (by positivity) (leg_fits (mem_range.mp hj)) ω
      push_cast at h
      exact h.trans (mul_le_mul_of_nonneg_left (u j hj) (by norm_num))
    refine (mul_le_mul_of_nonneg_left (sum_le_sum c) (by positivity :
      (0:ℝ) ≤ 4 * scales n)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    ring
  refine (pow_le_pow_left₀ (total_nn ..) g (e+1)).trans ?_
  rw [mul_pow,fee]
  refine mul_le_mul_of_nonneg_left ((sample_power ..).trans ?_) (by positivity)
  exact single_le_sum (f := fun j => sampleCost s (stopping (2^j)) n (e+1) ω)
    (fun _ _ => sample_nn ..) hi

theorem fee_int (hs : 0 < s) (n k : ℕ) :
    Integrable (fee s n k) (law 3 s) :=
  (integrable_finsetSum (range (scales n)) fun i _ =>
    (sample_stats hs (stopping (2^i)) n k).1).const_mul _

theorem total_int (hs : 0 < s) (n e : ℕ) :
    Integrable (fun ω => total s n ω ^ (e+1)) (law 3 s) := by
  refine (fee_int hs n (e+1)).mono'
    ((total_stats hs n).1.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (total_nn ..) _)]
  exact total_fee ..

end Dyadic

namespace Dyadic
open Real Pin TraceArc Gap.Wind MeshLift
variable {s : ℝ} {n t j i : ℕ} {x : Loc} {ω : Ω}

theorem fee_estimate (hs : 0 < s) {v : ℝ} (k : ℕ)
    (h : ∀ P : Finset (Point 3 n),
      (∫ ω, actualScatter s 0 P ω ^ k ∂law 3 s) / V n ^ k ≤ v) :
    (∫ ω, fee s n k ω ∂law 3 s) ≤ (128 * (scales n:ℝ)^2)^k * (scales n * v) := by
  have g (i : ℕ) : (∫ ω, sampleCost s (stopping (2^i)) n k ω ∂law 3 s) ≤ v := by
    rw [(sample_stats hs ..).2]
    exact (Law.mono _ (g := fun _ => v) h).trans_eq (Law.const _ v)
  unfold fee
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (sample_stats hs ..).1)]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun i _ => g i) ?_) (by positivity)
  rw [sum_const,card_range,nsmul_eq_mul]

/-- A single clock statistic pays for *every* choice of disjoint arcs,
even if the choice depends on the entire clock configuration. -/
theorem total_moments :
    ∀ᶠ s : ℝ in atTop, ∀ e : ℕ,
      Polylog (fun n => ∫ ω, total s n ω ^ (e+1) ∂law 3 s) := by
  filter_upwards [scatter_moments,eventually_gt_atTop 0] with s b hs
  intro e
  obtain ⟨k,y⟩ := b e
  refine ((((slow_const 128).mul (scales_small.pow 2)).pow (e+1)).mul
    (scales_small.mul (slow_log.pow k))).mono ?_
  filter_upwards [y] with n g
  rw [abs_of_nonneg (integral_nonneg fun ω => pow_nonneg (total_nn ..) _)]
  exact (integral_mono (total_int hs n e) (fee_int hs n (e+1)) (total_fee s n e)).trans
    (fee_estimate hs _ fun P => g P 0)

theorem crest_power_int (hs : 0 < s) (n e : ℕ) :
    Integrable (fun ω => crest s n ω ^ (e+1)) (law 3 s) := by
  refine (total_int hs n e).mono' ((crest_int hs n).aemeasurable.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (crest_nn ..) _)]
  exact pow_le_pow_left₀ (crest_nn ..) (max_price ..) _

theorem crest_moments :
    ∀ᶠ s : ℝ in atTop, ∀ e : ℕ,
      Polylog (fun n => ∫ ω, crest s n ω ^ (e+1) ∂law 3 s) := by
  filter_upwards [total_moments,eventually_gt_atTop 0] with s z hs
  intro e
  refine (z e).mono (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (integral_nonneg fun ω => pow_nonneg (crest_nn ..) _)]
  exact integral_mono (crest_power_int hs n e) (total_int hs n e)
    fun ω => pow_le_pow_left₀ (crest_nn ..) (max_price ..) _

end Dyadic

end PD3
