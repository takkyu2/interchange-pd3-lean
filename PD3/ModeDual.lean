module

public import PD3.Centering

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Tent

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N J j k r R : ℕ} (C : Chart 3 N G)

open Moving

variable (F f : X → ℝ)

variable (o : X) {t : ℕ}

theorem top_band (m : Moving.Top N t) (b : RangeEnd N J) :
    pairing G F (fun x => f x - level C f t o) (2^J) ^ 2 ≤
      1024*centerLoss t * modes G F J * G.energy ∅ f := by
  let g := fun x => f x - level C f t o
  have v : (N:ℝ)^2 ≤ 1024 * (↑(2^J:ℕ):ℝ)^2 := by
    rw [show (1024:ℝ) = 32^2 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast b.2) _
  have p := center_pos t
  have d := G.nonneg ∅ f
  have h := (contraction C g (by positivity) b.small).trans
    ((center_all C f o m).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left v p) d))
  unfold pairing
  refine (sum_mul_sq_le_sq_mul_sq ..).trans ?_
  refine (mul_le_mul_of_nonneg_left h (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  have z := mul_le_mul_of_nonneg_right (band_le F G (le_refl J)) (mul_nonneg p d)
  linarith only [z]

def dualLoss (J t : ℕ) : ℝ := 3 * (1679616 * J^2 + 1024*centerLoss t)

theorem dual_nonneg (J t : ℕ) : 0 ≤ dualLoss J t := by
  have := center_pos t
  unfold dualLoss
  positivity

/-- The constant part is kept separate. No lower bound on the density
of pins is needed to control the other modes. -/
theorem dual (m : Moving.Top N t) (b : RangeEnd N J) :
    (∑ x, F x * f x)^2 ≤
      dualLoss J t * modes G F J * G.energy ∅ f +
      3 * (∑ x, F x)^2 * level C f t o ^ 2 := by
  let z := level C f t o
  let g := fun x => f x-z
  let Q := pairing G F g (2^J)
  let A := (∑ x, F x*g x) - Q
  let B := (∑ x, F x)*z
  have e : (∑ x, F x*f x) = A + Q + B := by
    simp [A,B,g,sum_mul,mul_sub,sum_sub_distrib]
  have h := bulk C F g b.small
  rw [remove_constant] at h
  have w := top_band C F f o m b
  rw [e,dualLoss]
  have r : (A+Q+B)^2 ≤ 3*(A^2 + Q^2 + B^2) := by
    linarith only [sq_nonneg (A-Q),sq_nonneg (Q-B),sq_nonneg (A-B)]
  refine r.trans ?_
  unfold A Q B g z
  unfold g z at h
  linarith only [h,w]

end Tent
end Gap

end PD3
