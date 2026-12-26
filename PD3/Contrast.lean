module

public import PD3.TopSpread

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real
variable {x y z c a δ ε : ℝ}


open Stein
variable {θ t : ℝ}

def contrast (t y : ℝ) := (cos (√2*y) - 2*t*cos y + t^2)/4

theorem contrast_norm (b : t ∈ Set.Icc (0:ℝ) 1) (y : ℝ) :
    |contrast t y| ≤ 1 := by
  have v := mul_le_of_le_one_right b.1 b.2
  have p := mul_le_mul_of_nonneg_left (cos_le_one y) b.1
  have q := mul_le_mul_of_nonneg_left (neg_one_le_cos y) b.1
  rw [contrast,abs_le]
  constructor <;> nlinarith only [v,p,q,b.2,sq_nonneg t,cos_le_one (√2*y),neg_one_le_cos (√2*y)]

theorem contrast_lip (a : x ∈ Set.Icc (0:ℝ) 1) (b : y ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    |contrast x z - contrast y z| ≤ |x-y| := by
  rw [show contrast x z - contrast y z = (x-y)*((x+y-2*cos z)/4) by unfold contrast; ring,
    abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [a.1,b.1,a.2,b.2,neg_one_le_cos z,cos_le_one z]

theorem matching_lip (h : 0 < θ) (c x y z : ℝ) :
    |contrast (shrink θ c x) z - contrast (shrink θ c y) z| ≤ (|c|/θ)*|x-y| :=
  (contrast_lip (damp_range _) (damp_range _) z).trans (shrink_lip h c x y)


theorem angle_sum (u : x ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    cos (z + arccos x) + cos (z + -arccos x) = 2*x*cos z := by
  rw [cos_add,cos_add,cos_neg,sin_neg,cos_arccos (by linarith [u.1]) u.2]
  ring

theorem twice_damp (x : ℝ) : damp (2*x) = damp x ^ 2 := by
  have e : max (2*x) 0 = 2 * max x 0 := by
    rw [mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 2 by norm_num),mul_zero]
  rw [damp,damp,← exp_nat_mul,e]
  congr 1
  norm_num
  ring

theorem contrast_split (u : t ∈ Set.Icc (0:ℝ) 1) (z Q : ℝ) :
    contrast t z - (damp Q - t)^2 / 4 =
      ((cos (√2*z + 0) - damp (2*Q) * cos 0) -
       (cos (z + arccos t) - damp Q * cos (arccos t)) -
       (cos (z + -arccos t) - damp Q * cos (-arccos t))) / 4 := by
  rw [contrast,twice_damp,cos_zero,add_zero,cos_neg,cos_arccos (by linarith [u.1]) u.2]
  linarith only [angle_sum u z]

end Detect

end PD3
