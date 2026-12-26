module

public import PD3.PowerRemove

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment

def deletionDepth (n : ℕ) := 2 * Real.log (n+1)

theorem depth_zero : deletionDepth 0 = 0 := by simp [deletionDepth]
theorem depth_pos (n : ℕ) : 0 ≤ deletionDepth n :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by simp))

theorem depth_mono {m n : ℕ} (h : m ≤ n) : deletionDepth m ≤ deletionDepth n :=
  mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl)) (by norm_num)

theorem depth_step (n : ℕ) : 1 ≤ ((n:ℝ)+1)*(deletionDepth (n+1)-deletionDepth n) := by
  let m : ℝ := n+1
  have a : 1 ≤ m := by simp [m]
  have b : 0 < m := by linarith
  have r := Real.log_le_sub_one_of_pos (show 0 < m/(m+1) by positivity)
  rw [Real.log_div b.ne' (by positivity)] at r
  have c : 1 ≤ 2*m*(1-m/(m+1)) := by
    field_simp
    linarith
  unfold deletionDepth
  push_cast
  change 1 ≤ m*(2*Real.log (m+1)-2*Real.log m)
  linarith only [c,mul_le_mul_of_nonneg_left r b.le]

end Current.Moment

end PD3
