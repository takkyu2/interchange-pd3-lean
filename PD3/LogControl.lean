module

public import PD3.PowerControl

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
variable {a f g : ℕ → ℝ}

def sideR (n : ℕ) := (side n:ℝ)
def logSide (n : ℕ) := log (sideR n)

abbrev Polylog := Below logSide
abbrev Moderate := Below sideR

theorem sideR_ge (n : ℕ) : 3 ≤ sideR n := by
  unfold sideR side
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem sideR_pos (n : ℕ) : 0 < sideR n := by linarith [sideR_ge n]

theorem sideR_top : Tendsto sideR atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n 3)
    tendsto_id)

theorem logSide_top : Tendsto logSide atTop atTop :=
  tendsto_log_atTop.comp sideR_top

theorem slow_const (x : ℝ) : Polylog (fun _ => x) := Below.const logSide_top x
theorem slow_log : Polylog logSide := Below.base logSide_top
theorem mod_const (x : ℝ) : Moderate (fun _ => x) := Below.const sideR_top x
theorem mod_side : Moderate sideR := Below.base sideR_top

theorem vol_cube (n : ℕ) : V n = sideR n ^ 3 := by rw [V,volumeN,sideR,Nat.cast_pow]

theorem mod_volume : Moderate V := by
  simpa only [← vol_cube] using mod_side.pow 3

theorem powLog_zero (k : ℕ) :
    Tendsto (fun n => logSide n ^ k / sideR n) atTop (𝓝 0) := by
  simpa only [Function.comp_def,one_mul,add_zero,logSide] using
    (tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp sideR_top

theorem Below.div_side (h : Polylog f) :
    Tendsto (fun n => f n / sideR n) atTop (𝓝 0) := by
  obtain ⟨k,e⟩ := h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (powLog_zero k)
  filter_upwards [e] with n hn
  rw [abs_div,abs_of_pos (sideR_pos n)]
  exact div_le_div_of_nonneg_right hn.2 (sideR_pos n).le

theorem Below.lt_side (h : Polylog f) : ∀ᶠ n in atTop, |f n| < sideR n := by
  filter_upwards [h.abs.div_side.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact (div_lt_one (sideR_pos _)).mp hn

theorem Below.moderate (h : Polylog f) : Moderate f :=
  mod_side.mono (h.lt_side.mono fun _ e => e.le)

theorem Below.log_small (h : Moderate f) (p : ∀ᶠ n in atTop, 1 ≤ f n) :
    Polylog (fun n => log (f n)) := by
  obtain ⟨k,e⟩ := h
  refine ((slow_const (k:ℝ)).mul slow_log).mono ?_
  filter_upwards [e,p] with n hn hp
  rw [abs_of_nonneg (log_nonneg hp),logSide,← log_pow]
  exact log_le_log (zero_lt_one.trans_le hp) ((le_abs_self _).trans hn.2)

end Gap.Wind

end PD3
