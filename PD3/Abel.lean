module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Real

def abel (v : ℕ → ℝ) (r : ℝ) := (1-r)^2 * ∑' j, v j * r^j

def regular (v : ℕ → ℝ) : Prop :=
  ∀ j k, |√(v (j+k)) - √(v j)| ≤ √(v k)

namespace Abel

variable {v : ℕ → ℝ} {r K : ℝ}

theorem ballistic (h : regular v) (h0 : v 0 = 0) (hp : ∀ j, 0 ≤ v j) (j : ℕ) :
    v j ≤ (j:ℝ)^2 * v 1 := by
  have a (n) : √(v n) ≤ n * √(v 1) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      push_cast
      linarith [(abs_le.mp (h n 1)).2]
  have b := pow_le_pow_left₀ (sqrt_nonneg _) (a j) 2
  rwa [sq_sqrt (hp _),mul_pow,sq_sqrt (hp _)] at b

theorem series (h : regular v) (h0 : v 0 = 0) (hp : ∀ j, 0 ≤ v j)
    (hr : r ∈ Set.Ioo 0 1) : Summable fun j => v j * r^j := by
  have b := hasSum_sq_mul_geometric_of_norm_lt_one
    (show ‖r‖ < 1 by rw [norm_eq_abs,abs_of_pos hr.1]; exact hr.2)
  apply Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hp _) (pow_nonneg hr.1.le _)) _ (b.summable.mul_left (v 1))
  intro j
  refine (mul_le_mul_of_nonneg_right (ballistic h h0 hp j) (pow_nonneg hr.1.le _)).trans_eq ?_
  ring

def rate (n : ℕ) := exp (-(1/(n:ℝ)))

theorem rate_pow (n j : ℕ) : rate n ^ j = exp (-((j:ℝ) / n)) := by
  rw [rate,← exp_nat_mul]
  congr 1
  ring

theorem rate_mem {n : ℕ} (hn : 0 < n) : rate n ∈ Set.Ioo 0 1 := by
  refine ⟨exp_pos _,exp_lt_one_iff.mpr ?_⟩
  exact neg_neg_of_pos (by positivity)

theorem rate_limit : Tendsto rate atTop (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,(eventually_gt_atTop 0).mono fun _ hn => (rate_mem hn).2⟩
  unfold rate
  simpa only [neg_zero,exp_zero,Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)

theorem rate_lower {n : ℕ} (hn : 0 < n) : 1/2 ≤ (1-rate n)*n := by
  have b : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a : 0 < (n:ℝ) := by positivity
  have c : (1/(n:ℝ)+1)*rate n ≤ 1 := by
    rw [rate,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    exact add_one_le_exp _
  have d := mul_le_mul_of_nonneg_right c a.le
  have e : (1/(n:ℝ)+1)*rate n*n = (1+n)*rate n := by field_simp
  rw [e] at d
  have p := (rate_mem hn).2
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr p.le)]

theorem charge (h : regular v) (hp : ∀ j, 0 ≤ v j) (n : ℕ) :
    ((n:ℝ)+1)*v n ≤ 4 * ∑ j ∈ range (n+1), v j := by
  have b (j) (hj : j ∈ range (n+1)) : v n ≤ 2 * (v j + v (n+1-1-j)) := by
    have a := (abs_le.mp (h j (n+1-1-j))).2
    have e : j+(n+1-1-j) = n := by have := mem_range.mp hj; omega
    rw [e] at a
    have c := pow_le_pow_left₀ (sqrt_nonneg _)
      (show √(v n) ≤ √(v j) + √(v (n+1-1-j)) by linarith) 2
    nlinarith [sq_sqrt (hp n),sq_sqrt (hp j),sq_sqrt (hp (n+1-1-j)),
      sq_nonneg (√(v j)-√(v (n+1-1-j)))]
  have a := sum_le_sum b
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_range_reflect] at a
  push_cast at a
  linarith

theorem from_series (h : regular v) (h0 : v 0 = 0) (hp : ∀ j, 0 ≤ v j)
    {n : ℕ} (hn : 0 < n) :
    v n * exp (-1) ≤ 16 * abel v (rate n) * n := by
  have hr := rate_mem hn
  have rn : rate n ^ n = exp (-1) := by
    rw [rate_pow,div_self (by positivity : (n:ℝ) ≠ 0)]
  let a := ∑' j, v j * rate n ^ j
  have non (j : ℕ) : 0 ≤ v j * rate n ^ j := mul_nonneg (hp _) (pow_nonneg hr.1.le _)
  have ha : 0 ≤ a := tsum_nonneg non
  have le : (∑ j ∈ range (n+1), v j) * exp (-1) ≤ a := by
    rw [sum_mul]
    apply le_trans _ ((series h h0 hp hr).sum_le_tsum (range (n+1)) (fun j _ => non j))
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hp j)
    rw [← rn]
    exact pow_le_pow_of_le_one hr.1.le hr.2.le (Nat.le_of_lt_succ (mem_range.mp hj))
  have b := mul_le_mul_of_nonneg_right (charge h hp n) (exp_pos (-1)).le
  have c := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (rate_lower hn) 2) ha
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  change (n:ℝ) * (v n * exp (-1)) ≤ n * (16 * ((1-rate n)^2 * a) * n)
  linarith [mul_nonneg (hp n) (exp_pos (-1)).le]

theorem linear (h : regular v) (h0 : v 0 = 0) (hp : ∀ j, 0 ≤ v j)
    (t : Tendsto (abel v) (𝓝[<] 1) (𝓝 K)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, v n ≤ C * n := by
  obtain ⟨M,hm⟩ := (t.comp rate_limit).cauchySeq.isBounded_range.bddAbove
  refine ⟨16*(|M|+1)/exp (-1),by positivity,fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl|hn
  · simp [h0]
  have u : abel v (rate n) ≤ |M|+1 :=
    (show abel v (rate n) ≤ M from hm ⟨n,rfl⟩).trans (by linarith [le_abs_self M])
  rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  exact (from_series h h0 hp (Nat.pos_of_ne_zero hn)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num)) (by positivity))

end Abel

end PD3
