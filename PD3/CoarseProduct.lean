module

public import PD3.CoarsePattern

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {F : Fourth I}

def pairWeight (f : I → ℝ) (i j : I) := if i = j then 0 else f i*f j

omit [Fintype I] in
theorem symmetry (f : I → ℝ) (i j : I) : pairWeight f i j = pairWeight f j i := by
  by_cases a : i = j
  · rw [a]
  simp [pairWeight,a,Ne.symm a,mul_comm]

omit [Fintype I] in
theorem row_weight (f : I → ℝ) (a : i ∈ U) : sideSum U (pairWeight f) i = f i*(T U f-f i) := by
  rw [sideSum,← add_sum_erase _ _ a]
  rw [T,← add_sum_erase _ _ a]
  simp only [pairWeight,ite_true,zero_add,add_sub_cancel_left,mul_sum]
  exact sum_congr rfl fun j h => ite_eq_right (mem_erase.mp h).1.symm

omit [Fintype I] in
theorem total_weight (U : Finset I) (f : I → ℝ) :
    ∑ i ∈ U, sideSum U (pairWeight f) i = T U f ^ 2 - Z U f := by
  rw [sum_congr rfl (fun _ a => row_weight f a)]
  simp only [T,Z,pow_two,mul_sub,sum_sub_distrib,← sum_mul]

omit [Fintype I] in
theorem row_bound (U : Finset I) (f : I → ℝ) :
    ∑ i ∈ U, sideSum U (pairWeight f) i ^ 2 ≤ 2 * sizeSq U f ^ 2 := by
  have z := fourth_diag U f
  refine le_trans (b := 2*(Z U f * T U f ^ 2 + quartic U f)) ?_ ?_
  · rw [Z,quartic,sum_mul,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i h => ?_
    rw [row_weight f h]
    nlinarith only [sq_nonneg (f i*T U f+f i^2)]
  unfold sizeSq
  nlinarith only [z,mul_nonneg (Z_nn U f) (sq_nonneg (T U f)),sq_nonneg (T U f^2)]

omit [Fintype I] in
theorem pair_bound (U : Finset I) (f : I → ℝ) :
    ∑ i ∈ U, ∑ j ∈ U, pairWeight f i j ^ 2 ≤ sizeSq U f ^ 2 := by
  refine le_trans (b := Z U f ^ 2) ?_ (pow_le_pow_left₀ (Z_nn ..)
    (le_add_of_nonneg_right (sq_nonneg _)) 2)
  rw [pow_two,Z,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [pairWeight,← mul_pow]
  split
  · simpa using sq_nonneg (f i * f j)
  exact le_rfl

theorem product_bound (h : Sym U F) (d : 0 ≤ p) (g : OffBound U F p) (f : I → ℝ) :
    product U F (pairWeight f) ≤ 25*p*sizeSq U f^2 := by
  obtain ⟨u,v,w,a,b,c,e⟩ := h.combo_form d g
  have y : product U F (pairWeight f) = product U (combo u v w) (pairWeight f) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    by_cases r : i = j
    · simp [pairWeight,r]
    refine congrArg (· * pairWeight f i j) (sum_congr rfl fun k hk =>
      sum_congr rfl fun l hl => ?_)
    by_cases s : k = l
    · simp [pairWeight,s]
    rw [e i hi j hj k hk l hl r s]
  rw [y,combo_eval _ _ _ _ (symmetry f),total_weight]
  have q : (T U f^2-Z U f)^2 ≤ sizeSq U f^2 := by
    unfold sizeSq; nlinarith only [mul_nonneg (Z_nn U f) (sq_nonneg (T U f))]
  have r₀ := mul_le_mul ((le_abs_self _).trans a) q (sq_nonneg _) d
  have r₁ := mul_le_mul
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans b) (by norm_num : (0:ℝ) ≤ 4))
    (row_bound U f) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have r₂ := mul_le_mul
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans c) (by norm_num : (0:ℝ) ≤ 2))
    (pair_bound U f) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  linarith only [r₀,r₁,r₂]

end Coarse
end Marks

end PD3
