module

public import PD3.LogControl

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
variable {a f g : ℕ → ℝ}

def Rapid (f : ℕ → ℝ) := ∀ k : ℕ, ∀ᶠ n in atTop, |f n| * sideR n ^ k ≤ 1

theorem Rapid.small (u : Rapid f) : Polylog f := by
  refine (slow_const 1).mono ?_
  simpa only [pow_zero,mul_one] using u 0

theorem Rapid.prod (u : Rapid f) (v : Moderate g) : Rapid (fun n => g n * f n) := by
  obtain ⟨i,h⟩ := v
  intro k
  filter_upwards [h,u (i+k)] with n hn b
  have t := sideR_pos n
  rw [abs_mul]
  rw [pow_add,← mul_assoc,mul_comm |f n|] at b
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn.2 (abs_nonneg _))
    (pow_nonneg t.le _)).trans b

theorem rapid_exp (e : ∀ k : ℕ, ∀ᶠ n in atTop, (k:ℝ)*logSide n ≤ f n) :
    Rapid (fun n => exp (-f n)) := by
  intro k
  filter_upwards [e k] with n b
  rw [abs_of_pos (exp_pos _),← exp_log (pow_pos (sideR_pos n) k),
    ← exp_add,log_pow,exp_le_one_iff]
  unfold logSide at b
  linarith only [b]

theorem rapid_volume : Rapid (fun n => exp (-V n)) := by
  apply rapid_exp
  intro k
  filter_upwards [((slow_const (k:ℝ)).mul slow_log).lt_side] with n b
  have r : 1 ≤ sideR n := by linarith [sideR_ge n]
  rw [vol_cube]
  exact (le_abs_self _).trans (b.le.trans (le_self_pow₀ r (by decide)))

theorem rapid_log_square {c : ℝ} (p : 0 < c) (h : ∀ᶠ n in atTop, logSide n ^ 2 ≤ f n) :
    Rapid (fun n => exp (-(c * f n))) := by
  apply rapid_exp
  intro k
  filter_upwards [h,logSide_top.eventually (eventually_ge_atTop ((k:ℝ)/c))] with n b a
  have q := (div_le_iff₀ p).mp a
  have z : 0 ≤ logSide n := log_nonneg (by linarith [sideR_ge n])
  exact (mul_le_mul_of_nonneg_right q z).trans ((le_of_eq (by ring :
    logSide n*c*logSide n = c*logSide n^2)).trans (mul_le_mul_of_nonneg_left b p.le))

end Gap.Wind

end PD3
