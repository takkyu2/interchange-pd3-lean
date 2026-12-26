module

public import PD3.PowerKept

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {x y d s z L : ℝ}

def costPower (e : ℕ) : ℝ := (3*e+1)*2^e

def returnPower (e : ℕ) :=
  costPower e * (4*costPower e*2^e+1)^e

theorem costPower_pos (e : ℕ) : 0 ≤ costPower e := by unfold costPower; positivity
theorem returnPower_pos (e : ℕ) : 0 ≤ returnPower e :=
  mul_nonneg (costPower_pos e) (pow_nonneg (by have := costPower_pos e; positivity) _)

theorem power_absorb (e : ℕ) (a : 0 ≤ x) (b : 0 ≤ y) :
    (3*e+1)*(2*(x+y))^e*y ≤ x^(e+1)/4 + returnPower e*y^(e+1) := by
  have c := costPower_pos e
  rw [mul_pow,← mul_assoc]
  change costPower e * (x+y)^e * y ≤ _
  rcases le_total x (4*costPower e*2^e*y) with w|w
  · apply le_add_of_nonneg_of_le (by positivity)
    have d : x+y ≤ (4*costPower e*2^e+1)*y := by linarith only [w]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d e) c) b).trans_eq ?_
    rw [mul_pow,returnPower,pow_succ]
    ring
  apply le_add_of_le_of_nonneg _ (mul_nonneg (returnPower_pos e) (by positivity))
  have v : 1 ≤ costPower e :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))
  have h : y ≤ x := (le_mul_of_one_le_left b (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) v) (one_le_pow₀ (by norm_num)))).trans w
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show x+y ≤ 2*x by linarith) e) c) b).trans ?_
  rw [mul_pow,pow_succ]
  linarith only [mul_le_mul_of_nonneg_left w (pow_nonneg a e)]

end Current.Moment

end PD3
