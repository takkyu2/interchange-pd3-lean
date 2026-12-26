module

public import PD3.LatticeComparison

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open Real
variable {s : ℝ} {n t : ℕ}

open Gap.Wind

theorem wide_fit (t : ℕ) : t ≤ volumeN (wide t) := by
  have a : t ≤ wide t := (Nat.le_add_right t 3).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) (t+3))
  exact (a.trans (Nat.le_add_right _ 3)).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)

theorem wide_slow : Polylog (fun t => logSide (wide t)) := by
  have u : Moderate (fun t => sideR (wide t)) := by
    simpa [sideR,side,wide] using (mod_side.pow 4).add (mod_const 3)
  exact u.log_small (Eventually.of_forall fun t => (by
    linarith only [sideR_ge (wide t)] : 1 ≤ sideR (wide t)))

theorem stopped_slow :
    ∀ᶠ s : ℝ in atTop, Polylog (fun t => stoppedSecond s t / t) := by
  filter_upwards [simple_moment,eventually_gt_atTop 0] with s v hs
  obtain ⟨k,z⟩ := v
  refine (((slow_const 32).mul (wide_slow.pow k)).add (slow_const (26*jumpExp s))).mono ?_
  filter_upwards [wide_top.eventually z,eventually_gt_atTop 0] with t y ht
  have p : 0 ≤ stoppedSecond s t := integral_nonneg fun _ => sq_nonneg _
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have a : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have r : 0 ≤ jumpExp s := (exp_pos _).le
  have b := y t (wide_fit t)
  unfold arcMoment at b
  linarith only [wide_price hs t,b,mul_le_mul_of_nonneg_right a r]

theorem raw_slow :
    ∀ᶠ s : ℝ in atTop, Polylog (fun t => rawSecond s t / t) := by
  filter_upwards [stopped_slow,eventually_gt_atTop 0] with s h hs
  refine h.mono (Eventually.of_forall fun t => ?_)
  have p : 0 ≤ rawSecond s t := integral_nonneg fun _ => sq_nonneg _
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (raw_le_stopped hs t) (Nat.cast_nonneg _)

/-- No assumption of a limiting diffusivity. The time dependence is
at most polylogarithmic after division by the number of periods. -/
theorem conditional_slow :
    ∀ᶠ s : ℝ in atTop, Polylog (fun t => varInfinite s t / t) := by
  filter_upwards [raw_slow,eventually_gt_atTop 0] with s h hs
  have p := h.mul (slow_const (theta 3 s)⁻¹)
  refine p.abs.mono (Eventually.of_forall fun t => le_of_eq ?_)
  rw [var_eq hs,div_right_comm,div_eq_mul_inv (rawSecond s t / t)]

end Pin

end PD3
