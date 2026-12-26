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

theorem cubic_bound {x y z : ℝ} (h : |x-z| ≤ 8*R) (g : |y-z| ≤ 12*R) :
    (y-x) * (y^3-x^3) ≤ (y-x)^2 * (6*z^2 + 624*R^2) := by
  have a := pow_le_pow_left₀ (abs_nonneg _) h 2
  have b := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at a b
  have u : x^2+y*x+y^2 ≤ 6*z^2+624*R^2 := by
    nlinarith only [a,b,sq_nonneg (x-y),sq_nonneg (x-2*z),sq_nonneg (y-2*z)]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left u (sq_nonneg (y-x)))

theorem cubic_pair (h : ∀ i j, |c i j| ≤ R) (i j : I) :
    (draw I).E (fun σ => jump c σ i j *
        (score c (σ * swap i j)^3 - score c σ^3)) ≤
    (draw I).E (fun σ => jump c σ i j ^ 2) * (6*second c + 624*R^2) := by
  let U := draw I
  rw [← pin_mean i j,← Law.mul_const]
  apply Law.mono
  intro τ
  have e : 6 * second c + 624*R^2 = U.E (fun σ => 6 * score c σ^2 + 624*R^2) := by
    rw [Law.add,Law.const_mul,Law.const]; rfl
  rw [e,← Law.const_mul]
  apply Law.mono
  intro σ
  let ρ := fixPair i j τ σ
  have x := score_pin h i j τ σ
  have y : |score c (ρ * swap i j) - score c σ| ≤ 12*R := by
    refine (abs_sub_le _ (score c ρ) _).trans ?_
    rw [score_diff]
    exact (add_le_add (jump_bound h ..) x).trans_eq (by ring)
  have t := cubic_bound x y
  have u : jump c (fixPair i j τ σ) i j = jump c τ i j := by
    simp only [jump,(fixed_pair i j τ σ).1,(fixed_pair i j τ σ).2]
  unfold ρ at t
  rw [score_diff,u] at t
  rw [u]
  exact t

theorem fourth (h : ∀ i j, |c i j| ≤ R) (z : ∑ i, ∑ j, c i j = 0) :
    (draw I).E (fun σ => score c σ^4) ≤ second c * (6*second c + 624*R^2) := by
  cases isEmpty_or_nonempty I with
  | inl a => simp [second,score]
  | inr a =>
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * (Fintype.card I:ℝ))
    have w := exchange z (fun x => x^3)
    simp only [show ∀ x : ℝ, x*x^3 = x^4 from fun x => by ring] at w
    rw [← w,← mul_assoc,← jump_square z]
    simp only [sum_mul]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => cubic_pair h i j

end Stein

end PD3
