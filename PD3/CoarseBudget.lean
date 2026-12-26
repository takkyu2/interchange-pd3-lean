module

public import PD3.CoarseGroup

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

def width (B : Finset I) := (B.card:ℝ) + 1

def debris (S : Finset I) (f : I → ℝ) := (T S f)^4 + (highEntry f)^2

def allowance (S B : Finset I) (f : I → ℝ) :=
  Z S f^2/width B + width B^4 * debris S f

def budget (S B : Finset I) (f : I → ℝ) := Z S f^2 + width B^4 * debris S f

omit [Fintype I] [DecidableEq I] in
theorem width_one (B : Finset I) : 1 ≤ width B := by simp [width]

omit [Fintype I] [DecidableEq I] in
theorem width_pos (B : Finset I) : 0 < width B := lt_of_lt_of_le one_pos (width_one B)

omit [DecidableEq I] in
theorem debris_nn (S : Finset I) (f : I → ℝ) : 0 ≤ debris S f :=
  add_nonneg (by positivity) (by positivity)

omit [DecidableEq I] in
theorem cost_le (S B : Finset I) (f : I → ℝ) :
    allowance S B f ≤ budget S B f :=
  add_le_add_left (div_le_self (sq_nonneg _) (width_one B)) _

omit [DecidableEq I] [Fintype I] in
theorem cauchy (B : Finset I) (f : I → ℝ) :
    T B f^2 ≤ width B*Z B f := by
  have v : T B f^2 ≤ B.card*Z B f := by
    simpa [T,Z] using sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) f
  exact v.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Z_nn _ _))

omit [DecidableEq I] in
theorem active_peak (B : Finset I) (f : I → ℝ) :
    Z B f ≤ width B*highEntry f := by
  refine le_trans (sum_le_sum fun i (_ : i ∈ B) => entry_le f i) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (highEntry_nn f)

omit [DecidableEq I] in
theorem piece (S B : Finset I) (f : I → ℝ) (n : ℕ) (h : n ≤ 2) :
    width B^n * Z B f^2 ≤ width B^4 * debris S f := by
  have l := width_pos B
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Z_nn _ _) (active_peak B f) 2) (pow_nonneg l.le n)) ?_
  rw [mul_pow,← mul_assoc,← pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (width_one _) (by omega))
    (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)

omit [DecidableEq I] in
theorem net_piece (S B : Finset I) (f : I → ℝ) (n : ℕ) (h : n ≤ 4) :
    width B^n * T S f^4 ≤ width B^4 * debris S f := by
  have l := width_pos B
  exact mul_le_mul (pow_le_pow_right₀ (width_one _) h)
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity) (by positivity)

theorem size_budget (h : B ⊆ S) (f : I → ℝ) :
    sizeSq (S \ B) f^2 ≤ 4*Z S f^2 + 32*width B^4 * debris S f := by
  have w := width_pos B
  have z : Z (S \ B) f ≤ Z S f :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
  have u : sizeSq (S \ B) f ≤ Z S f + 2*(T S f)^2 + 2*(width B * Z B f) := by
    rw [sizeSq,show T (S \ B) f = T S f - T B f from sum_sdiff_eq_sub h]
    linarith only [z,sq_nonneg (T S f+T B f),cauchy B f]
  have l := net_piece S B f 0 (by decide)
  have r := piece S B f 2 (by decide)
  have d := pow_le_pow_left₀ (add_nonneg (Z_nn _ _) (sq_nonneg _)) u 2
  simp only [sizeSq] at d ⊢
  linarith only [d,l,r,sq_nonneg (Z S f - 2*(T S f)^2),
    sq_nonneg (Z S f + 2*(T S f)^2 - 2*(width B * Z B f)),
    sq_nonneg (width B*Z B f)]

theorem size_cost (h : B ⊆ S) (f : I → ℝ) :
    sizeSq (S \ B) f^2/width B ≤ 32*allowance S B f := by
  have z := size_budget h f
  refine le_trans (div_le_div_of_nonneg_right z (width_pos _).le) ?_
  rw [add_div,mul_div_assoc,allowance]
  have l := width_pos B
  have u := debris_nn S f
  linarith only [div_le_self (show 0 ≤ 32*width B^4 * debris S f by positivity) (width_one B),
    show 0 ≤ Z S f^2/width B by positivity]

theorem distance_cost (h : B ⊆ S) (f : I → ℝ) :
    (shuffle S).E (fun σ => (Z B (collect S B f σ) - Z S f)^2) ≤
      40072*allowance S B f := by
  refine (distance h f).trans ?_
  have u := size_cost h f
  have k : width B * Z B f^2 ≤ allowance S B f := by
    have w := width_pos B
    simpa [allowance] using (piece S B f 1 (by decide)).trans
      (le_add_of_nonneg_left (show 0 ≤ Z S f^2/width B by positivity))
  simp only [width,div_eq_mul_inv] at k u ⊢
  linarith only [u,k]

theorem quartic_budget (S B : Finset I) (f : I → ℝ) :
    width B * quartic (S \ B) f ≤ budget S B f := by
  have w := width_pos B
  have k : quartic (S \ B) f ≤ Z S f * highEntry f := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun i _ _ => show 0 ≤ f i ^ 4 by positivity)) ?_
    rw [Z,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [show f i ^ 4 = f i ^ 2 * f i ^ 2 from by ring]
    exact mul_le_mul_of_nonneg_left (entry_le f i) (sq_nonneg _)
  have t : width B^2 * highEntry f^2 ≤ width B^4 * debris S f :=
    mul_le_mul (pow_le_pow_right₀ (width_one _) (by decide))
      (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left k w.le,t,sq_nonneg (Z S f-width B*highEntry f),
    sq_nonneg (Z S f),sq_nonneg (width B*highEntry f)]

end Coarse
end Marks

end PD3
