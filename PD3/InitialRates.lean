module

public import PD3.DecayRules

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
variable {f g h : ℕ → ℝ}
open Toth34.Grid Canopy MarkedCurrent
variable {B W n r k : ℕ} {s t d : ℝ}

theorem scale_decay (b : 100000 ≤ B) (w : 0 < W) (a : Levels) :
    PowerDecay (fun n => (slow B W n)⁻¹) := by
  refine PowerDecay.inv (B*(8*W+8)) (Nat.mul_pos (by omega) (by omega)) ?_
  filter_upwards [level_ok b a,(depth_top (by omega : 1 < B) w).eventually
    (eventually_ge_atTop 1)] with n g u
  refine le_trans ?_ (slow_dominates g.1 w u)
  rw [vol_cube]
  exact le_self_pow₀ (by linarith only [sideR_ge n]) (by decide)

theorem rate_decay (b : 100000 ≤ B) (w : 0 < W) (a : Levels) (r : ℕ) (s d : ℝ) :
    PowerDecay (fun n => penalty B r (depth B W n) s d) := by
  simpa only [div_eq_mul_inv,slow,penalty] using
    ((scale_decay b w a).prod (slow_const (ceiling B r s d))).sqrt

theorem level_log (b : 100000 ≤ B) (a : Levels) :
    Polylog (fun n => (level B n:ℝ)) := by
  apply mode_log
  filter_upwards [level_ok b a] with n g
  exact (Nat.pow_le_pow_left (by omega : 2 ≤ B) _).trans g.1.large

theorem rapid_depth {j : ℕ → ℕ} (B R : ℕ) (D : ℝ)
    (h : ∀ᶠ n in atTop, logSide n^2 ≤ (2:ℝ)^j n) :
    Rapid (fun n => depthCost B R (side n) (j n) D) := by
  have z := rapid_log_square (log_pos (by norm_num : (1:ℝ) < 2)) h
  have e (n : ℕ) : exp (-(log 2 * (2:ℝ)^j n)) = (1/2:ℝ)^(2^j n) := by
    have u : (2:ℝ)^j n = ((2^j n:ℕ):ℝ) := by push_cast; rfl
    rw [exp_neg,one_div,inv_pow,mul_comm,u,Real.exp_nat_mul,exp_log (by positivity)]
  simp_rw [e] at z
  have a := (mod_side.pow 3).add
    ((((mod_const 2).mul (bound_reach B R)).add (mod_const 1)).pow 3)
  exact (z.prod (mod_const D)).prod a

theorem fail_rapid (b : 100000 ≤ B) (w : 0 < W) (a : Levels) (R : ℕ) (D : ℝ) :
    Rapid (fun n => depthCost B R (side n) (depth B W n) D) := by
  refine rapid_depth B R D ?_
  filter_upwards [((scale_decay b w a).prod (slow_log.pow 2)).limit.eventually
    (ge_mem_nhds zero_lt_one)] with n hn
  exact (div_le_one (by unfold slow; positivity : 0 < slow B W n)).mp
    (by rw [div_eq_mul_inv]; exact hn)

end Gap.Wind

end PD3
