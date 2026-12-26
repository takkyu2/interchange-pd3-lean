module

public import PD3.PowerReverse

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S : Type} [DecidableEq S] (P : Finset S) (f : S → ℝ) (e : ℕ)

def splitFactor (e : ℕ) : ℝ := 2*(e+1)*2^e

theorem splitFactor_pos (e : ℕ) : 0 ≤ splitFactor e := by unfold splitFactor; positivity

omit [DecidableEq S] in
/-- Power-sum decomposition inequality with coefficient one on the single-index terms. -/
theorem power_decompose (h : ∀ i ∈ P, 0 ≤ f i) :
    (∑ i ∈ P, f i)^(e+1) ≤
      (∑ i ∈ P, f i ^ (e+1)) +
        splitFactor e * ∑ i ∈ P, ((∑ x ∈ P, f x)-f i)^e*f i := by
  classical
  cases e with
  | zero =>
    simp only [zero_add,pow_one,pow_zero,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (splitFactor_pos _) (sum_nonneg h))
  | succ e =>
    let S := ∑ i ∈ P, f i
    have u := sum_le_sum (s := P) fun i hi => one_split e (h i hi) (single_le_sum h hi)
    simp only [sub_mul,sum_sub_distrib,← mul_sum,sum_add_distrib] at u
    have v := mul_le_mul_of_nonneg_left (reverse_interaction P f e h)
      (show (0:ℝ) ≤ (e+1:ℝ)*2^(e+1) by positivity)
    have k := sum_nonneg (s := P) (f := fun i => (S-f i)^(e+1)*f i)
      (fun i hi => mul_nonneg (pow_nonneg (sub_nonneg.mpr (single_le_sum h hi)) _) (h i hi))
    have t := mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 2^(e+1) by positivity)
    unfold S at t
    unfold splitFactor
    push_cast
    rw [pow_succ _ (e+1)]
    simp only [pow_succ _ (e+1)]
    linarith only [v,u,t]

end Current.Moment

end PD3
