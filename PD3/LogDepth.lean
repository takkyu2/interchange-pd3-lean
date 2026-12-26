module

public import PD3.RapidControl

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

/-- Only the depth, not the maximal available hierarchy level, sets the
number of sites to test together. -/
def testLevel (n : ℕ) := Nat.log 2 ⌈logSide n ^ 2⌉₊ + 1
def tests (n : ℕ) := (2:ℝ)^testLevel n
def thinning (n : ℕ) := 1 / tests n

theorem tests_ge (n : ℕ) : 2 ≤ tests n := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 1 ≤ testLevel n from Nat.succ_le_succ (Nat.zero_le _))
  simpa [tests] using h

theorem tests_pos (n : ℕ) : 0 < tests n := by linarith [tests_ge n]

theorem thinning_pos (n : ℕ) : 0 < thinning n := one_div_pos.mpr (tests_pos n)

theorem thinning_half (n : ℕ) : thinning n ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (tests_ge n)

theorem tests_lower (n : ℕ) : logSide n^2 ≤ tests n := by
  refine (Nat.le_ceil _).trans ?_
  unfold tests testLevel
  have h := Nat.cast_le (α := ℝ) |>.mpr
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌈logSide n ^ (2:ℕ)⌉₊).le
  push_cast at h
  exact h

theorem tests_small : Polylog tests := by
  refine (((slow_log.pow 2).add (slow_const 1)).mul (slow_const 2)).mono ?_
  filter_upwards [logSide_top.eventually (eventually_gt_atTop 0)] with n h
  rw [abs_of_pos (tests_pos n),tests,testLevel,pow_succ]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  refine le_trans ?_ (Nat.ceil_lt_add_one (sq_nonneg (logSide n))).le
  exact_mod_cast Nat.pow_log_le_self 2 (ne_of_gt (Nat.ceil_pos.mpr (by positivity : 0 < logSide n^2)))

theorem inv_thin : Polylog (fun n => (thinning n)⁻¹) := by
  simpa [thinning] using tests_small

theorem base_pow_small (B : ℕ) : Polylog (fun n => ((B^testLevel n:ℕ):ℝ)) := by
  refine (tests_small.pow B).mono (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _),tests,← pow_mul,mul_comm (testLevel n),pow_mul]
  exact_mod_cast Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := B)).le (testLevel n)

theorem offset_small (B i : ℕ) : Polylog (fun n => ((B^offset i (testLevel n):ℕ):ℝ)) := by
  simp only [offset,pow_add,Nat.cast_mul]
  exact ((slow_const _).mul (base_pow_small B)).mul (slow_const _)

theorem width_small (B R : ℕ) : Polylog (fun n => (width B R (testLevel n):ℝ)) := by
  simp only [width,Nat.cast_mul]
  exact (slow_const _).mul (base_pow_small B)

theorem offset_fits (b : 100000 ≤ B) (a : Levels) (i : ℕ) :
    ∀ᶠ n in atTop, offset i (testLevel n) ≤ level B n := by
  filter_upwards [level_ok b a,((slow_const ((1000*B:ℕ):ℝ)).mul (offset_small B i)).lt_side]
    with n hn u
  have e : 1000*B*B^offset i (testLevel n) < side n := by
    unfold sideR at u
    exact_mod_cast (lt_of_le_of_lt (le_abs_self _) u)
  by_contra! bad
  exact (not_le_of_gt hn.1.high) ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn.1.pos bad.le)).trans e.le)

end Gap.Wind

end PD3
