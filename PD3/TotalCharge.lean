module

public import PD3.ArcCharge

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Real Pin TraceArc Gap.Wind
variable {s : ℝ} {n t j i : ℕ} {x : Loc} {ω : Ω}

def total (s : ℝ) (n : ℕ) (ω : Ω) := (∑ x ∈ sites 3 n, price s n ω x) / V n

theorem total_eq (s : ℝ) (n : ℕ) (ω : Ω) :
    total s n ω = 4*scales n *
      ∑ i ∈ range (scales n), spaceAvg s n (2^i-1) (2^i) ω / (2:ℝ)^i := by
  unfold total price spaceAvg chargeAt
  rw [← mul_sum,sum_comm,mul_div_assoc,sum_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_div,div_right_comm]

theorem total_nn (s : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ total s n ω :=
  div_nonneg (sum_nonneg fun _ _ => price_nn ..) (V_pos n).le

theorem total_stats (hs : 0 < s) (n : ℕ) :
    Integrable (total s n) (law 3 s) ∧
      (∫ ω, total s n ω ∂law 3 s) = 4*scales n *
        ∑ i ∈ range (scales n), arcMoment s n (2^i) / (2:ℝ)^i := by
  have a (i : ℕ) : Integrable (fun ω => spaceAvg s n (2^i-1) (2^i) ω / (2:ℝ)^i) (law 3 s) :=
    (avg_int hs ..).div_const _
  have e : total s n = fun ω => 4*scales n *
      ∑ i ∈ range (scales n), spaceAvg s n (2^i-1) (2^i) ω / (2:ℝ)^i :=
    funext (total_eq s n)
  rw [e]
  refine ⟨(integrable_finsetSum _ (fun i _ => a i)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => a i)]
  simp only [integral_div,avg_expect hs,arcMoment]

theorem total_bound (hs : 0 < s) {u : ℝ}
    (h : ∀ t : ℕ, t ≤ volumeN n → arcMoment s n t ≤ 32*t*u) :
    (∫ ω, total s n ω ∂law 3 s) ≤ 128 * (scales n:ℝ)^2 * u := by
  rw [(total_stats hs n).2]
  have y (i) (b : i ∈ range (scales n)) :
      arcMoment s n (2^i) / (2:ℝ)^i ≤ 32*u := by
    rw [div_le_iff₀ (by positivity)]
    refine (h _ (leg_fits (mem_range.mp b))).trans_eq ?_
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left (sum_le_sum y) (by positivity :
    (0:ℝ) ≤ 4*scales n)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem total_small :
    ∀ᶠ s : ℝ in atTop, Polylog (fun n => ∫ ω, total s n ω ∂law 3 s) := by
  filter_upwards [simple_moment,eventually_gt_atTop 0] with s v hs
  obtain ⟨k,z⟩ := v
  refine (((slow_const 128).mul (scales_small.pow 2)).mul (slow_log.pow k)).mono ?_
  filter_upwards [z] with n hn
  rw [abs_of_nonneg (integral_nonneg (total_nn s n))]
  exact total_bound hs hn

end Dyadic

end PD3
