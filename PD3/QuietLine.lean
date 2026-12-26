module

public import PD3.CountSlow
public import PD3.MissedFee

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s d C A η Q : ℝ} {n r m k M : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] {y : I → Point 3 n} {ω : Ω}

/-- Suppress samples with large signed sum. This factor sees no order
variable and can therefore be kept through the conditional shuffle. -/
def quiet (x : ℝ) := 1 - min 1 |x|

theorem quiet_range (x : ℝ) : quiet x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (min_le_left ..),sub_le_self _ (le_min zero_le_one (abs_nonneg _))⟩

theorem quiet_change (x y : ℝ) : |quiet x - quiet y| ≤ |x-y| := by
  rw [quiet,quiet,sub_sub_sub_cancel_left]
  refine (abs_min_sub_min_le_max ..).trans ?_
  rw [sub_self,abs_zero]
  exact max_le (abs_nonneg _) ((abs_abs_sub_abs_le ..).trans_eq (abs_sub_comm ..))

theorem quiet_small (h : |d| ≤ 1/8) (x : ℝ) :
    quiet x * (d*x^2) ≤ min 1 |x| := by
  by_cases v : 1 ≤ |x|
  · rw [quiet,min_eq_left v,sub_self,zero_mul]; norm_num
  rw [min_eq_right (not_le.mp v).le,← mul_assoc]
  have a : quiet x * d ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.trans (by norm_num : (1:ℝ)/8 ≤ 1)))
      (quiet_range x).1).trans (by rw [mul_one]; exact (quiet_range x).2)
  refine (mul_le_of_le_one_left (sq_nonneg _) a).trans ?_
  rw [← sq_abs,pow_two]
  exact mul_le_of_le_one_left (abs_nonneg _) (not_le.mp v).le

def quietPay (d C : ℝ) : Payoff I :=
  fun S σ a b => quiet (T S b) * blockPay (byCard (lineWeight d)) C S σ a b

omit [DecidableEq I] in
theorem quiet_bounded (h : |d| ≤ 1/8) (z : 0 ≤ C) :
    BoundedTest (quietPay (I := I) d C) ((Fintype.card I:ℝ)^2 * C^2) := by
  intro S σ a b
  rw [quietPay,abs_mul,abs_of_nonneg (quiet_range _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (quiet_range _).2).trans
    (bounded_block (W := byCard (lineWeight d)) (fun S => line_bound h S.card) z S σ a b)

omit [DecidableEq I] in
theorem quiet_regular (h : |d| ≤ 1/8) (z : 0 ≤ C) :
    Regular (quietPay (I := I) d C) ((Fintype.card I:ℝ)^2 * C^2 * (Fintype.card I:ℝ) +
      (Fintype.card I:ℝ)^2 * (2*C)) := by
  intro S σ a b c y u v p q i j
  let f := blockPay (byCard (I := I) (lineWeight d)) C
  have w (S : Finset I) := line_bound h S.card
  have b₀ := bounded_block (W := byCard (lineWeight d)) w z S σ a b
  have e := regular_block (W := byCard (lineWeight d)) w z S σ a b c y u v p q i j
  have t : |quiet (T S b) - quiet (T S y)| ≤ Fintype.card I * (u+v) := by
    apply (quiet_change ..).trans
    rw [T,T,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun x _ => j x)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul (Nat.cast_le.mpr (card_le_univ _))
      (le_add_of_nonneg_left p) q (Nat.cast_nonneg _)
  change |quiet (T S b)*f S σ a b - quiet (T S y)*f S σ c y| ≤ _
  rw [show quiet (T S b)*f S σ a b - quiet (T S y)*f S σ c y =
    f S σ a b * (quiet (T S b)-quiet (T S y)) + quiet (T S y)*(f S σ a b-f S σ c y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (quiet_range _).1,add_mul, mul_assoc _ (Fintype.card I:ℝ)]
  exact add_le_add (mul_le_mul b₀ t (abs_nonneg _) (by positivity))
    ((mul_le_of_le_one_left (abs_nonneg _) (quiet_range _).2).trans e)

end Marks

end PD3
