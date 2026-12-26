module

public import PD3.Tier

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real Toth34.Grid
namespace Gap.Wind
open Canopy
variable {f g : ℕ → ℝ} {B W k n r : ℕ} {s d : ℝ}

theorem tier_lower (n k : ℕ) :
    (logSide n ^ (k+1))^2 ≤ (2:ℝ)^tier k n := by
  rw [tier,pow_mul,← pow_mul,mul_comm (k+1),pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (tests_lower n) _

theorem tier_rate (B r : ℕ) (s d : ℝ) (p : Polylog f) :
    ∃ k : ℕ, Tendsto (fun n => f n * penalty B r (tier k n) s d) atTop (𝓝 0) := by
  let A := √|ceiling B r s d|
  obtain ⟨k,e⟩ := p.mul (slow_const A)
  refine ⟨k,?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (logSide_top.const_div_atTop 1)
  filter_upwards [e] with n hn
  have t : 0 < logSide n := by linarith only [hn.1]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ penalty B r (tier k n) s d from sqrt_nonneg _)]
  have u : penalty B r (tier k n) s d ≤ A / logSide n ^ (k+1) := by
    unfold penalty
    refine (sqrt_le_sqrt (div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity)
      (tier_lower n k))).trans_eq ?_
    rw [sqrt_div (abs_nonneg _),sqrt_sq (by positivity)]
  refine (mul_le_mul_of_nonneg_left u (abs_nonneg _)).trans ?_
  rw [← mul_div_assoc,← abs_of_nonneg (show 0 ≤ A from sqrt_nonneg _),← abs_mul]
  exact (div_le_div_of_nonneg_right hn.2 (by positivity)).trans_eq
    (by rw [pow_succ]; field_simp)

end Gap.Wind

end PD3
