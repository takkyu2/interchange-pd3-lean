module

public import PD3.FlagLaw
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers
namespace Flags

variable {I : Type} [DecidableEq I] [Fintype I] {p q : ℝ}

open Real

def count (T : Finset I) (h : I → Bool) := (T.filter (fun i => h i = true)).card

def field (I : Type) [DecidableEq I] [Fintype I] (p : ℝ) := joint fun _ : I => Law.coin p

omit [DecidableEq I] [Fintype I] in
theorem exp_count (T : Finset I) (h : I → Bool) (t : ℝ) :
    exp (t * count T h) = ∏ i ∈ T, exp (t * ind (h i = true)) := by
  rw [← exp_sum,← mul_sum]
  congr 2
  unfold count
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases a : h i = true <;> simp [a]

theorem mgf (a : 0 ≤ p) (b : p ≤ 1) (T : Finset I) (t : ℝ) :
    (field I p).E (fun h => exp (t*count T h)) = (1 + p*(exp t-1))^T.card := by
  let f := fun i : I => fun u : Bool => if i ∈ T then exp (t*ind (u = true)) else 1
  have v (h : I → Bool) : exp (t*count T h) = ∏ i, f i (h i) := by
    unfold f
    rw [exp_count,← prod_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [v]
  rw [field,joint_prod _ f]
  have e (i) : (Law.coin p).E (f i) = if i ∈ T then (1 + p*(exp t-1)) else 1 := by
    by_cases h : i ∈ T
    · simp [Law.E,f,h,Law.coin_true a b,Law.coin_false a b]
      ring
    simp [f,h]
  simp_rw [e]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

theorem mgf_le (a : 0 ≤ p) (b : p ≤ 1) (T : Finset I) (t : ℝ) :
    (field I p).E (fun h => exp (t*count T h)) ≤ exp (T.card*p*(exp t-1)) := by
  rw [mgf a b,mul_assoc,exp_nat_mul]
  apply pow_le_pow_left₀
  · nlinarith [mul_nonneg a (exp_pos t).le]
  linarith [add_one_le_exp (p*(exp t-1))]

theorem no_choice (a : 0 ≤ p) (b : p ≤ 1) (T : Finset I) :
    (field I p).prob (fun h => count T h = 0) ≤ exp (-(T.card:ℝ)*p/2) := by
  refine ((field I p).mono (g := fun h => exp (-1*count T h)) ?_).trans
    ((mgf_le a b T (-1)).trans ?_)
  · intro h
    by_cases k : count T h = 0
    · simp [k]
    rw [ind_false k]
    exact (exp_pos _).le
  have u : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg (Nat.cast_nonneg T.card) a)]

theorem too_many (a : 0 ≤ p) (b : p ≤ 1) (T : Finset I)
    {K : ℝ} (k : 4*(T.card*p) ≤ K) :
    (field I p).prob (fun h => K < (count T h:ℝ)) ≤ exp (-K/2) := by
  have h (w) : ind (K < (count T w:ℝ)) ≤ exp (-K) * exp (1*count T w) := by
    by_cases e : K < (count T w:ℝ)
    · rw [ind_true e,← exp_add,one_le_exp_iff]
      linarith
    rw [ind_false e]
    positivity
  apply ((field I p).mono h).trans
  rw [Law.const_mul]
  refine (mul_le_mul_of_nonneg_left (mgf_le a b T 1) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have h' : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  linarith only [k,mul_le_mul_of_nonneg_left h' (mul_nonneg (Nat.cast_nonneg T.card) a)]

end Flags

end PD3
