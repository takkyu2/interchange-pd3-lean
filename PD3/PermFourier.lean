module

public import PD3.PermTaylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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

def weighted (c : I → I → ℝ) (b t : ℝ) :=
  exp ((t^2-1) * second c/2) * (draw I).E (fun σ => cos (t * score c σ + b))

def slope (c : I → I → ℝ) (b t : ℝ) :=
  exp ((t^2-1) * second c/2) *
    ((second c * t) * (draw I).E (fun σ => cos (t * score c σ + b)) -
     (draw I).E (fun σ => score c σ * sin (t * score c σ + b)))

theorem slope_formula (c : I → I → ℝ) (b t : ℝ) :
    HasDerivAt (weighted c b) (slope c b t) t := by
  have a : HasDerivAt (fun u => (draw I).E (fun σ => cos (u * score c σ + b)))
      (- (draw I).E (fun σ => score c σ * sin (t * score c σ + b))) t := by
    rw [← Law.neg]
    unfold Law.E
    apply HasDerivAt.fun_sum
    intro σ _
    have h := (((hasDerivAt_id' t).mul_const (score c σ)).add_const b).cos
    refine HasDerivAt.const_mul _ ?_
    simpa only [one_mul,neg_mul,mul_comm (sin _)] using h
  have h := (((((hasDerivAt_id' t).pow 2).sub_const 1).mul_const (second c)).div_const 2).exp
  unfold weighted slope
  convert h.mul a using 1
  norm_num [Pi.pow_apply]
  ring

theorem slope_le (h : ∀ i j, |c i j| ≤ R) (z : ∑ i, ∑ j, c i j = 0)
    (u : t ∈ Ico (0:ℝ) 1) (b : ℝ) : ‖slope c b t‖ ≤ second c * (12*R) := by
  rw [slope,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
    ((abs_sub_comm ..).le.trans (fourier_error h z ⟨u.1,u.2.le⟩ b))
  rw [exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_one₀ u.1 u.2.le)) (second_nn c)) (by norm_num)

/-- A finite-population characteristic function bound, valid for every phase.
The scale is the exact second moment of the centered permutation sum. -/
theorem gaussian (h : ∀ i j, |c i j| ≤ R) (z : ∑ i, ∑ j, c i j = 0) (b : ℝ) :
    |(draw I).E (fun σ => cos (score c σ + b)) - exp (-second c/2) * cos b| ≤
      second c * (12*R) := by
  have a := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (slope_formula c b t).hasDerivWithinAt) (fun _ u => slope_le h z u b)
  simpa [weighted,Real.norm_eq_abs] using a

end Stein

end PD3
