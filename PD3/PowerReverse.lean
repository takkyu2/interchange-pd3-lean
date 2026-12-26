module

public import PD3.PowerSplit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S : Type} [DecidableEq S] (P : Finset S) (f : S → ℝ) (e : ℕ)

variable (h : ∀ i ∈ P, 0 ≤ f i)
include h

omit [DecidableEq S] in
theorem diagonal_le :
    ∑ i ∈ P, f i ^ (e+1) ≤ (∑ i ∈ P, f i) ^ (e+1) := by
  rw [pow_succ,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h i hi) (single_le_sum h hi) _) (h i hi)

theorem reverse_interaction :
    (∑ i ∈ P, f i ^ (e+1) * ((∑ x ∈ P, f x) - f i)) ≤
      ∑ i ∈ P, ((∑ x ∈ P, f x)-f i)^(e+1)*f i := by
  have k (x) (hx : x ∈ P) : ((∑ y ∈ P, f y) - f x) = ∑ y ∈ P.erase x, f y :=
    (sum_erase_eq_sub hx).symm
  have a : (∑ i ∈ P, f i ^ (e+1) * ((∑ x ∈ P, f x) - f i)) =
      ∑ i ∈ P, ∑ j ∈ P, if i ≠ j then f i ^ (e+1)*f j else 0 := by
    refine sum_congr rfl fun i hi => ?_
    rw [k i hi,mul_sum,← sum_filter,show P.filter (i ≠ ·) = P.erase i by ext; simp [ne_comm,and_comm]]
  rw [a,sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter,show P.filter (· ≠ i) = P.erase i by ext; simp [and_comm],← sum_mul,k i hi]
  exact mul_le_mul_of_nonneg_right (diagonal_le _ _ e
    (fun j hj => h _ (mem_erase.mp hj).2)) (h i hi)

end Current.Moment

end PD3
