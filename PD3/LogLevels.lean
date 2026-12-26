module

public import PD3.LogDepth

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
variable {a f g : ℕ → ℝ}

open Toth34.Grid Canopy Probe Probe.Layout
variable {B R i N j : ℕ}

def fineLevel (n : ℕ) := Classical.choose (Moving.top_exists (show 0 < side n by unfold side; omega))

def lastLevel (n : ℕ) := Classical.choose (Tent.end_exists (le_max_left 16 (side n)))

theorem top_fine (n : ℕ) : Moving.Top (side n) (fineLevel n) :=
  Classical.choose_spec (Moving.top_exists (show 0 < side n by unfold side; omega))

theorem last_end : ∀ᶠ n in atTop, Tent.RangeEnd (side n) (lastLevel n) := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  have z : Tent.RangeEnd (max 16 (side n)) (lastLevel n) :=
    Classical.choose_spec (Tent.end_exists (le_max_left 16 (side n)))
  rwa [max_eq_right (by unfold side; omega : 16 ≤ side n)] at z

theorem mode_log {t : ℕ → ℕ} (h : ∀ᶠ n in atTop, 2^(t n) ≤ side n) :
    Polylog (fun n => (t n:ℝ)) := by
  refine (slow_log.mul (slow_const (1/log 2))).mono ?_
  filter_upwards [h] with n b
  rw [abs_of_nonneg (Nat.cast_nonneg _),← mul_div_assoc,mul_one,
    le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)),← log_pow]
  exact log_le_log (by positivity) (by unfold sideR; exact_mod_cast b)

theorem fine_small : Polylog (fun n => (fineLevel n:ℝ)) := by
  apply mode_log
  exact Eventually.of_forall fun n => by have := (top_fine n).1; omega

theorem last_small : Polylog (fun n => (lastLevel n:ℝ)) := by
  apply mode_log
  exact last_end.mono fun n h => by have := h.1; omega

theorem cap_small (a : Levels) : Polylog (fun n => capacity a (testLevel n)) :=
  (slow_const (multiplier a)).mul tests_small

theorem active_small (s : ℝ) : Polylog (fun n => 32*s / thinning n) :=
  (slow_const (32*s)).div inv_thin

end Gap.Wind

end PD3
