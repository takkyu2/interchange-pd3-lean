module

public import PD3.PermSum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Stein
open Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
  {c : I → I → ℝ} {R t v : ℝ}

theorem taylor_swap (h : ∀ i j, |c i j| ≤ R) {f g : ℝ → ℝ}
    (p : ∀ x y, |f y - f x - (y-x)*g x| ≤ (y-x)^2) (i j : I) :
    |(draw I).E (fun σ =>
      jump c σ i j * (f (score c (σ * swap i j)) - f (score c σ))) -
     (draw I).E (fun σ => jump c σ i j ^ 2 * g (score c σ))| ≤
      (draw I).E (fun σ => jump c σ i j ^ 2) * (4*R) := by
  rw [← Law.sub,← Law.mul_const]
  apply Marks.abs_mean
  intro σ
  have a := p (score c σ) (score c (σ * swap i j))
  rw [score_diff] at a
  rw [pow_two,mul_assoc,← mul_sub,abs_mul,mul_comm _ (4*R),← pow_two]
  exact mul_le_mul (jump_bound h ..) a (abs_nonneg _) ((abs_nonneg _).trans (jump_bound h σ i j))

theorem cov_swap (h : ∀ i j, |c i j| ≤ R) {g : ℝ → ℝ}
    (p : ∀ x y, |g x - g y| ≤ |x-y|) (i j : I) :
    |(draw I).E (fun σ => jump c σ i j ^ 2 * g (score c σ)) -
      (draw I).E (fun σ => jump c σ i j ^ 2) * (draw I).E (fun σ => g (score c σ))| ≤
      (draw I).E (fun σ => jump c σ i j ^ 2) * (8*R) := by
  refine pin_indep i j (fun _ => sq_nonneg _) (fun τ σ => ?_)
    (fun τ σ => (p ..).trans (score_pin h i j τ σ))
  simp only [jump,(fixed_pair i j τ σ).1,(fixed_pair i j τ σ).2]

theorem estimate_swap (h : ∀ i j, |c i j| ≤ R) {f g : ℝ → ℝ}
    (p : ∀ x y, |f y - f x - (y-x)*g x| ≤ (y-x)^2)
    (q : ∀ x y, |g x - g y| ≤ |x-y|) (i j : I) :
    |(draw I).E (fun σ =>
      jump c σ i j * (f (score c (σ * swap i j)) - f (score c σ))) -
      (draw I).E (fun σ => jump c σ i j ^ 2) * (draw I).E (fun σ => g (score c σ))| ≤
      (draw I).E (fun σ => jump c σ i j ^ 2) * (12*R) := by
  refine (abs_sub_le _ _ _).trans ((add_le_add (taylor_swap h p i j) (cov_swap h q i j)).trans_eq ?_)
  ring

theorem bound (h : ∀ i j, |c i j| ≤ R) (z : ∑ i, ∑ j, c i j = 0) {f g : ℝ → ℝ}
    (p : ∀ x y, |f y - f x - (y-x)*g x| ≤ (y-x)^2)
    (q : ∀ x y, |g x - g y| ≤ |x-y|) :
    |(draw I).E (fun σ => score c σ * f (score c σ)) -
     second c * (draw I).E (fun σ => g (score c σ))| ≤ second c * (12*R) := by
  cases isEmpty_or_nonempty I with
  | inl a => simp [second,score]
  | inr a =>
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * (Fintype.card I:ℝ))
    rw [← abs_of_pos (by positivity : 0 < 4 * (Fintype.card I:ℝ)),← abs_mul,
      abs_of_pos (by positivity : 0 < 4 * (Fintype.card I:ℝ)),mul_sub,← mul_assoc,← mul_assoc,
      ← exchange z,← jump_square z]
    simp only [sum_mul,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => estimate_swap h p q i j)

end Stein

end PD3
