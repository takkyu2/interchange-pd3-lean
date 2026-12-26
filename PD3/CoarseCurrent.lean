module

public import PD3.CoarseBudget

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

def current (S B : Finset I) (f : I → ℝ) (σ : Perm I) :=
  width B * T B (collect S B f σ)^2

def energy (S B : Finset I) (f : I → ℝ) (σ : Perm I) :=
  Z B (collect S B f σ)

theorem net_algebra {b x y : ℝ} (h : 1 ≤ b) :
    |b*(x-y)^2-b*y^2| ≤ 2*(b^2*x^2)+y^2 := by
  have v : b*x^2 ≤ b^2*x^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (b*x-y),sq_nonneg (b*x+y),v,
    mul_nonneg (zero_le_one.trans h) (sq_nonneg x)]

theorem net_shift (S B : Finset I) (f : I → ℝ) :
    |(shuffle S).E (current S B f) -
      width B * (shuffle S).E (fun σ => remain S B f σ ^ 2)| ≤
    2*(width B^2*T S f^2) + (shuffle S).E (fun σ => remain S B f σ ^ 2) := by
  rw [← Law.const_mul,← Law.sub]
  have h (σ) : |current S B f σ - width B * remain S B f σ ^ 2| ≤
      2*(width B^2*T S f^2) + remain S B f σ ^ 2 := by
    rw [current,total_collect]
    exact net_algebra (width_one _)
  rw [abs_le]
  constructor
  · have k := Law.mono (shuffle S) (fun σ => (abs_le.mp (h σ)).1)
    rwa [Law.neg,Law.add,Law.const] at k
  have k := Law.mono (shuffle S) (fun σ => (abs_le.mp (h σ)).2)
  rwa [Law.add,Law.const] at k

theorem net_compare {m a x z b t u : ℝ} (h : 1 ≤ b) (p : 0 ≤ x)
    (v : z ≤ x) (r : |a-z/b| ≤ 2/b^2*x) (s : |m-b*a| ≤ 2*t+a) (ku : 0 ≤ u) (g : z+u = e) :
    |m-e| ≤ 2*t+5*(x/b)+u := by
  have w : 0 < b := by linarith
  have k : 2/b^2*x ≤ 2*(x/b) := by
    rw [div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) w (by nlinarith)
  have l := (abs_le.mp r).2.trans k
  have j : |b*a-z| ≤ 2*(x/b) := by
    rw [show b*a-z=b*(a-z/b) by field_simp,abs_mul,abs_of_pos w]
    refine (mul_le_mul_of_nonneg_left r w.le).trans_eq ?_
    field_simp
  rw [abs_le] at j s ⊢
  constructor <;> linarith only [div_le_div_of_nonneg_right v w.le,l,s,j,g,ku]

theorem current_mean (h : B ⊆ S) (f : I → ℝ) :
    ((shuffle S).E (current S B f) - Z S f)^2 ≤ 2415*allowance S B f := by
  have n : 0 ≤ sizeSq (S \ B) f := add_nonneg (Z_nn ..) (sq_nonneg _)
  have t := net_compare (width_one B) n (le_add_of_nonneg_right (sq_nonneg _))
    (second_remain h f) (net_shift S B f) (Z_nn B f) (show Z (S \ B) f + Z B f = Z S f from sum_sdiff h)
  have w := width_pos B
  have a := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs] at a
  have b : (sizeSq (S \ B) f/width B)^2 ≤ 32*allowance S B f := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) w
      (by nlinarith [width_one B])).trans (size_cost h f)
  have r : Z B f^2 ≤ allowance S B f := by
    simpa [allowance] using (piece S B f 0 (by decide)).trans
      (le_add_of_nonneg_left (show 0 ≤ Z S f^2/width B by positivity))
  have u : (width B^2*T S f^2)^2 ≤ allowance S B f := by
    rw [mul_pow,← pow_mul,← pow_mul]
    exact (net_piece S B f 4 le_rfl).trans (le_add_of_nonneg_left (by positivity))
  have v (x y z : ℝ) : (2*x+5*y+z)^2 ≤ 12*x^2+75*y^2+3*z^2 := by
    linarith only [sq_nonneg (2*x-5*y),sq_nonneg (2*x-z),sq_nonneg (5*y-z)]
  exact a.trans ((v ..).trans (by linarith only [b,r,u]))

theorem current_sq (h : B ⊆ S) (f : I → ℝ) :
    (shuffle S).E (fun σ => current S B f σ ^ 2) ≤ 26648*budget S B f := by
  have q (x y : ℝ) : ((x-y)^2)^2 ≤ 8*(x^4+y^4) := by
    have k : (x-y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x+y)]
    linarith only [pow_le_pow_left₀ (sq_nonneg _) k 2,sq_nonneg (x^2-y^2)]
  simp only [current,total_collect,mul_pow,Law.const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (Law.mono _ fun _ => q ..) (sq_nonneg _)) ?_
  rw [Law.const_mul,Law.add,Law.const]
  have w := width_pos B
  have u := mul_le_mul_of_nonneg_left (fourth_remain h f) (sq_nonneg (width B))
  change _ ≤ width B^2 * (104/width B^2*_ + 2/width B*_) at u
  rw [mul_add,← mul_assoc,← mul_assoc (width B^2) (2/_),
    show width B^2*(104/width B^2) = 104 by field_simp,
    show width B^2*(2/width B) = 2*width B by field_simp] at u
  have k := net_piece S B f 2 (by decide)
  have v := quartic_budget S B f
  have d := size_budget h f
  unfold budget at *
  linarith only [u,k,v,d,sq_nonneg (Z S f)]

end Coarse
end Marks

end PD3
