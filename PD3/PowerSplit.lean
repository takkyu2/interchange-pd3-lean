module

public import PD3.PowerArc

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {x y d s z L : ℝ}

theorem power_pair (x y : ℝ) (e : ℕ) (u : 0 ≤ x) (v : 0 ≤ y) :
    (x+y)^e ≤ 2^e*(x^e+y^e) := by
  rcases le_total x y with k|k
  · refine (pow_le_pow_left₀ (by positivity) (show x+y ≤ 2*y by linarith) e).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg u _)) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (show x+y ≤ 2*x by linarith) e).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg v _)) (by positivity)

theorem power_increment (e : ℕ) (a : 0 ≤ y) (b : y ≤ s) :
    s^(e+1) - y^(e+1) ≤ (e+1:ℝ)*s^e*(s-y) := by
  have c := a.trans b
  induction e with
  | zero => simp
  | succ e ih =>
    have z := mul_le_mul_of_nonneg_left ih c
    have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a b (e+1)) (sub_nonneg.mpr b)
    push_cast
    simp only [pow_succ] at z k ⊢
    linarith only [z,k]

theorem one_split (e : ℕ) (a : 0 ≤ y) (b : y ≤ s) :
    (s^(e+1)-y^(e+1))*y ≤
      (e+1:ℝ)*2^(e+1)*((s-y)^(e+1)*y + y^(e+1)*(s-y)) := by
  have c := a.trans b
  have d := sub_nonneg.mpr b
  refine (mul_le_mul_of_nonneg_right (power_increment e a b) a).trans ?_
  have z := power_pair (s-y) y e d a
  rw [sub_add_cancel] at z
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left z (by positivity)) d) a).trans ?_
  rw [pow_succ 2,pow_succ (s-y),pow_succ y]
  have t := mul_nonneg (show 0 ≤ (e+1:ℝ)*2^e by positivity)
    (mul_nonneg (mul_nonneg (add_nonneg (pow_nonneg d e) (pow_nonneg a e)) d) a)
  linarith only [t]

end Current.Moment

end PD3
