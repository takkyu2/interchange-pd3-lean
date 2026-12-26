module

public import PD3.PermStein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Stein
open Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
  {c : I → I → ℝ} {R t v : ℝ}

open Real Set

theorem quad_rem {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (h : ∀ x y, |g x-g y| ≤ |x-y|) (x y : ℝ) :
    |f y - f x - (y-x)*g x| ≤ (y-x)^2 := by
  let F (u : ℝ) := f (x + u*(y-x)) - f x - u*(y-x)*g x
  let D (u : ℝ) := (g (x + u*(y-x)) - g x)*(y-x)
  have a (u : ℝ) : HasDerivAt F (D u) u := by
    have b := (hasDerivAt_id' u).mul_const (y-x)
    have e := ((hd _).comp u (b.const_add x)).sub_const (f x)
    unfold F D
    convert e.sub (b.mul_const (g x)) using 1
    · rfl
    ring
  have b (u : ℝ) (j : u ∈ Ico (0:ℝ) 1) : ‖D u‖ ≤ (y-x)^2 := by
    unfold D
    rw [Real.norm_eq_abs,abs_mul,← sq_abs (y-x),pow_two]
    refine mul_le_mul_of_nonneg_right ((h ..).trans ?_) (abs_nonneg _)
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg j.1]
    exact mul_le_of_le_one_left (abs_nonneg _) j.2.le
  have w := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun u _ => (a u).hasDerivWithinAt) b
  simpa [F,Real.norm_eq_abs] using w

theorem cos_test (u : t ∈ Icc (0:ℝ) 1) (b x y : ℝ) :
    |t * cos (t*x+b) - t * cos (t*y+b)| ≤ |x-y| := by
  rw [← mul_sub,abs_mul,abs_of_nonneg u.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) u.2).trans ((abs_cos_sub_cos_le ..).trans ?_)
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg u.1]
  exact mul_le_of_le_one_left (abs_nonneg _) u.2

theorem sin_test (u : t ∈ Icc (0:ℝ) 1) (b x y : ℝ) :
    |sin (t*y+b) - sin (t*x+b) - (y-x)*(t * cos (t*x+b))| ≤ (y-x)^2 := by
  refine quad_rem (f := fun z => sin (t*z+b)) ?_ (cos_test u b) x y
  intro z
  have v := (((hasDerivAt_id' z).const_mul t).add_const b).sin
  simpa only [mul_one,mul_comm t (cos _)] using v

theorem fourier_error (h : ∀ i j, |c i j| ≤ R) (z : ∑ i, ∑ j, c i j = 0)
    (u : t ∈ Icc (0:ℝ) 1) (b : ℝ) :
    |(draw I).E (fun σ => score c σ * sin (t * score c σ + b)) -
      (second c * t) * (draw I).E (fun σ => cos (t * score c σ + b))| ≤
      second c * (12*R) := by
  rw [mul_assoc,← Law.const_mul]
  exact bound h z (sin_test u b) (cos_test u b)

end Stein

end PD3
