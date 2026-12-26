module

public import PD3.RankGap

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real
variable {x y z c a δ ε : ℝ}

/-- The derivative of exp is bounded below on the segment of length at
most one starting from a fixed cost c. Larger deviations are truncated. -/
theorem exp_difference (p : 0 ≤ a) (v : a ≤ 1) (h : 0 ≤ c) (g : x ≤ y)
    (t : y ≤ c+1) :
    (a/2 * exp (-(c+1))) * (y-x) ≤ exp (-(a*x)/2) - exp (-(a*y)/2) := by
  have k : exp (-(c+1)) ≤ exp (-(a*y)/2) :=
    exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left t p,
      mul_le_of_le_one_left (show 0 ≤ c+1 by linarith) v])
  have u := mul_le_mul_of_nonneg_right
    (add_one_le_exp (-(a*x)/2 - -(a*y)/2)) (exp_pos (-(a*y)/2)).le
  rw [← exp_add,sub_add_cancel] at u
  have b := mul_le_mul_of_nonneg_left k (mul_nonneg (div_nonneg p (by norm_num))
    (sub_nonneg.mpr g) : 0 ≤ (a/2)*(y-x))
  linarith only [b,u]

theorem exp_detect (p : 0 ≤ a) (v : a ≤ 1) (h : 0 ≤ c) (z : ℝ) :
    (a/2 * exp (-(c+1))) * min 1 |z-c| ≤ |exp (-(a*z)/2) - exp (-(a*c)/2)| := by
  rcases le_total z c with g|g
  · rw [abs_sub_comm z c,abs_of_nonneg (sub_nonneg.mpr g)]
    exact (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans
      ((exp_difference p v h g (by linarith)).trans (le_abs_self _))
  rw [abs_of_nonneg (sub_nonneg.mpr g),abs_sub_comm]
  let y := min (c+1) z
  have e : min 1 (z-c) = y-c := by unfold y; rw [← min_sub_sub_right,add_sub_cancel_left]
  rw [e]
  have j : c ≤ y := le_min (by linarith) g
  have t : exp (-(a*z)/2) ≤ exp (-(a*y)/2) := exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left (show y ≤ z from min_le_right ..) p])
  exact (exp_difference p v h j (min_le_left ..)).trans
    ((sub_le_sub_left t _).trans (le_abs_self _))


def blind (j : ℕ) (x : ℝ) := max 0 (1 - ((j:ℝ)+1)*x)

theorem blind_bounds (j : ℕ) (a : 0 ≤ x) : blind j x ∈ Set.Icc 0 1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem blind_limit (h : 0 < x) : Tendsto (fun j => blind j x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/x))] with j h'
  exact (max_eq_left (sub_nonpos.mpr ((div_le_iff₀ h).mp
    (h'.trans (le_add_of_nonneg_right zero_le_one))))).symm

theorem mask_le (j : ℕ) (x : ℝ) (t : y ∈ Set.Icc (0:ℝ) 1) :
    y ≤ blind j x + ((j:ℝ)+1) * (x*y) := by
  have a : (1-((j:ℝ)+1)*x)*y ≤ blind j x :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) t.1).trans
      (mul_le_of_le_one_right (le_max_left ..) t.2)
  linarith

theorem stir (p : 0 ≤ a) (v : a ≤ 1) (h : 0 ≤ c) (z : ℝ) :
    a * min 1 |z-c| ≤ (2 / exp (-(c+1))) * |exp (-(a*z)/2) - exp (-(a*c)/2)| := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  linarith only [exp_detect p v h z]


end Detect

end PD3
