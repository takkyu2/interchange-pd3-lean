module

public import PD3.BandUniform

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Wind
variable {k i l r J : ℕ} {ρ x y : ℝ}

open Real
variable {ε : ℝ}

theorem widths (h : 640000 ≤ i) :
    ((2:ℝ)^(i/800))^800 ≤ ((2^i:ℕ):ℝ) ∧ ((2^i:ℕ):ℝ) ≤ ((2:ℝ)^(i/800))^801 := by
  push_cast
  rw [← pow_mul,← pow_mul]
  exact ⟨pow_le_pow_right₀ (by norm_num) (by omega),pow_le_pow_right₀ (by norm_num) (by omega)⟩

def bandEnvelope (k i : ℕ) : ℝ := (i+1:ℝ)^k * exp (-(log 2 / 800) * (i+1)) * 2

theorem env_nonneg (k i : ℕ) : 0 ≤ bandEnvelope k i := by
  unfold bandEnvelope
  positivity

theorem env_sum (k : ℕ) : Summable (bandEnvelope k) := by
  have h := summable_pow_mul_exp_neg_nat_mul k
    (div_pos (log_pos (by norm_num : (1:ℝ) < 2)) (show (0:ℝ)<800 by norm_num))
  unfold bandEnvelope
  simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr h).mul_right 2

theorem env_le (k i : ℕ) : (i+1:ℝ)^k / (2:ℝ)^(i/800) ≤ bandEnvelope k i := by
  have v : (i+1:ℝ) ≤ ((↑(i/800:ℕ):ℝ)+1)*800 := by exact_mod_cast (show i+1 ≤ (i/800+1)*800 by omega)
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have a : -(↑(i/800:ℕ):ℝ)*log 2 ≤ -(log 2/800)*((i:ℝ)+1)+log 2 := by
    linarith [mul_le_mul_of_nonneg_right v l.le]
  have w := exp_le_exp.mpr a
  rw [neg_mul,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),exp_add,
    exp_log (by norm_num : (0:ℝ)<2)] at w
  unfold bandEnvelope
  rw [mul_assoc, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left w (by positivity)


theorem env_tail (k : ℕ) (h : 0 < ε) :
    ∀ᶠ J in atTop, ∀ m : ℕ, (∑ i ∈ Ico J (m+1), bandEnvelope k i) ≤ ε := by
  filter_upwards [(tendsto_sum_nat_add (bandEnvelope k)).eventually (gt_mem_nhds h)] with J b
  intro m
  have u := (summable_nat_add_iff J).mpr (env_sum k)
  rw [sum_Ico_eq_sum_range]
  simp_rw [Nat.add_comm J]
  exact (u.sum_le_tsum _ (fun i _ => env_nonneg k (i+J))).trans b.le

theorem cap_power (k : ℕ) : ∃ q : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ l : ℕ, logSide n ^ q ≤ (2:ℝ)^l →
      (lastLevel n + 1:ℝ)^(k+1) / (2:ℝ)^l ≤ ε := by
  obtain ⟨q,f⟩ := (last_small.add (slow_const 1)).pow (k+1)
  refine ⟨q+1,?_⟩
  intro ε h
  filter_upwards [f,logSide_top.eventually (eventually_ge_atTop (1/ε))] with n a b
  intro l c
  have z : 0 ≤ logSide n := by linarith [a.1]
  rw [div_le_iff₀ (by positivity)]
  refine (le_abs_self _).trans (a.2.trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c h.le)
  rw [pow_succ,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) (by rw [mul_comm]; exact (div_le_iff₀ h).mp b)



theorem one_level {a : ℝ} (v : 0 ≤ x) (h : a ≤ 14*(x/2^(min (i/800) l)))
    (e : i ≤ m) (k : ℕ) :
    (i+1:ℝ)^k * a ≤ (bandEnvelope k i + (m+1:ℝ)^k/2^l) * (14*x) := by
  have g := env_nonneg k i
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (i+1:ℝ)^k)).trans ?_
  rw [show (i+1:ℝ)^k * (14 * (x/2^min (i/800) l)) =
    ((i+1:ℝ)^k/2^min (i/800) l)*(14*x) by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases min_choice (i/800) l with h|h <;> rw [h]
  · exact (env_le k i).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le g ?_
  gcongr

theorem tail_sum {a : ℕ → ℝ} (v : 0 ≤ x) (k : ℕ)
    (c : (m+1:ℝ)^(k+1)/2^l ≤ ε)
    (b : ∑ i ∈ Ico J (m+1), bandEnvelope k i ≤ ε)
    (h : ∀ i ∈ Ico J (m+1), a i ≤ 14*(x/2^(min (i/800) l))) :
    (∑ i ∈ Ico J (m+1), (i+1:ℝ)^k * a i) ≤ (28*ε)*x := by
  have z := sum_le_sum (s := Ico J (m+1)) fun i hi =>
    one_level v (h i hi) (Nat.le_of_lt_succ (mem_Ico.mp hi).2) k
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at z
  refine z.trans ?_
  rw [show 28*ε*x=(ε+ε)*(14*x) by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add b
  refine le_trans ?_ c
  rw [pow_succ',mul_div_assoc]
  have cc : ((Ico J (m+1)).card : ℝ) ≤ (m:ℝ)+1 := by
    rw [Nat.card_Ico]
    exact_mod_cast (Nat.sub_le (m+1) J)
  exact mul_le_mul_of_nonneg_right cc (by positivity)


end CurrentBand
end Gap

end PD3
