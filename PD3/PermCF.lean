module

public import PD3.PermGram
public import PD3.PermFourier

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Stein
open Equiv
variable {I A : Type} [Fintype I] [Fintype A] {R t v : ℝ}
variable {B δ : ℝ} {G : A → A → ℝ} {u w : A → I → ℝ}

open Real

def damp (x : ℝ) := exp (-(max x 0)/2)

theorem damp_range (x : ℝ) : damp x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (by have := le_max_right x 0; linarith)⟩

theorem exp_le_diff {x y : ℝ} (p : x ≤ 0) : exp x - exp y ≤ |x-y| := by
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,add_sub_cancel] at a
  have b := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (exp_pos x).le
  have d := mul_le_of_le_one_left (abs_nonneg (x-y)) (exp_le_one_iff.mpr p)
  linarith only [a,b,d]

theorem damp_lip (x y : ℝ) : |damp x - damp y| ≤ |x-y| := by
  have b (x : ℝ) : -(max x 0)/2 ≤ 0 := by linarith [le_max_right x 0]
  have a : |-(max x 0)/2 - -(max y 0)/2| ≤ |x-y| := by
    rw [show -(max x 0)/2 - -(max y 0)/2 = -(max x 0-max y 0)/2 by ring,
      abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (abs_max_sub_max_le_abs x y 0)
  unfold damp
  rw [abs_le]
  exact ⟨(by
    linarith only [(exp_le_diff (y := -(max x 0)/2) (b y)).trans
      ((abs_sub_comm ..).le.trans a)]),(exp_le_diff (b x)).trans a⟩

theorem damp_sub (x y a b : ℝ) :
    |damp x * cos a - damp y * cos b| ≤ |x-y| + |a-b| := by
  refine (abs_sub_le _ (damp y * cos a) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (damp_range y).1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
    (damp_lip ..)) ((mul_le_of_le_one_left (abs_nonneg _) (damp_range y).2).trans
      (abs_cos_sub_cos_le ..))

def fee (A : Type) [Fintype A] (B : ℝ) :=
  48 * vol A * (2 * factor A B) + factor A B + vol A

theorem fee_nn (A : Type) [Fintype A] (b : 0 ≤ B) : 0 ≤ fee A B := by
  unfold fee factor vol
  positivity

theorem characteristic [DecidableEq I] (p : 2 ≤ vol I) (wd : 1/(vol I-1) ≤ δ) (d : δ ≤ 1)
    (a : ∀ k i, |u k i| ≤ 1) (b : ∀ i j, |G i j| ≤ B) (b₀ : 0 ≤ B)
    (e : ∀ i j, |gram (w i) (w j) - G i j| ≤ δ) (t : ∀ k, |∑ i, w k i| ≤ δ)
    (m : ∀ k i, |w k i| ≤ δ) (x : ℝ) :
    |(draw I).E (fun σ => cos (fluct u w σ + x)) - damp (quadratic u G) * cos x| ≤
      fee A B * δ := by
  have f := gaussian (array_bound a m) (array_sum u w) (shift u w+x)
  have v := limit_variance p wd d a b e t
  have j := damp_sub (second (array u w)) (quadratic u G) (shift u w+x) x
  rw [add_sub_cancel_right] at j
  have k : 0 ≤ factor A B := by unfold factor vol; positivity
  have l : 0 ≤ δ := (one_div_pos.mpr (by linarith : 0 < vol I - 1)).le.trans wd
  have wv : second (array u w) ≤ 2 * factor A B := by
    have xq : |quadratic u G| ≤ factor A B := by
      refine (quadratic_bound a b).trans ?_
      unfold factor vol
      gcongr
      linarith
    linarith only [(abs_le.mp xq).2,(abs_le.mp v).2,mul_le_of_le_one_right k d]
  have y : damp (second (array u w)) = exp (-second (array u w)/2) := by
    rw [damp,max_eq_left (second_nn _)]
  rw [y] at j
  simp only [array_eq,← add_assoc,sub_add_cancel] at f
  refine (abs_sub_le _ _ _).trans ((add_le_add f (j.trans
    (add_le_add v (shift_bound a t)))).trans ?_)
  have z : 0 ≤ 12 * (vol A * (4*δ)) := by unfold vol; positivity
  exact (add_le_add (mul_le_mul_of_nonneg_right wv z) le_rfl).trans_eq
    (by unfold fee; ring)

end Stein

end PD3
