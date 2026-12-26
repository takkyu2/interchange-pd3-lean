module

public import PD3.PathRestriction

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open scoped BoundedContinuousFunction NNReal
variable {k D : ℕ} {x y : Observation k} {u v : unitInterval} {s K : ℝ}

variable {L : ℝ≥0} {C : ℝ} {φ : Observation k →ᵇ ℝ}

def offer (φ : Observation k →ᵇ ℝ) (C : ℝ) (z : Frame k D) (x : Observation k) :=
  φ x + C * (osc D x + min 1 (dist z (mesh k D x)))

def minorant (φ : Observation k →ᵇ ℝ) (C : ℝ) (z : Frame k D) :=
  ⨅ x, offer φ C z x

theorem minor_le (p : 0 ≤ C) (z : Frame k D) (x : Observation k) :
    minorant φ C z ≤ offer φ C z x := by
  apply ciInf_le
  refine ⟨-‖φ‖,?_⟩
  rintro _ ⟨y,rfl⟩
  have t := φ.norm_coe_le_norm y
  rw [Real.norm_eq_abs] at t
  exact (abs_le.mp t).1.trans (le_add_of_nonneg_right (mul_nonneg p
    (add_nonneg (osc_unit D y).1 (le_min zero_le_one dist_nonneg))))

theorem minor_add (p : 0 ≤ C) (z z' : Frame k D) :
    minorant φ C z ≤ minorant φ C z' + C * min 1 (dist z z') := by
  apply le_ciInf_add
  intro x
  refine (minor_le p z x).trans ?_
  have a : min 1 (dist z (mesh k D x)) ≤
      min 1 (dist z' (mesh k D x)) + min 1 (dist z z') := by
    by_cases t : 1 ≤ dist z z'
    · rw [min_eq_left t]
      exact (min_le_left ..).trans (le_add_of_nonneg_left (le_min zero_le_one dist_nonneg))
    rw [min_eq_right (le_of_not_ge t)]
    rcases le_total 1 (dist z' (mesh k D x)) with v|v
    · rw [min_eq_left v]
      exact (min_le_left ..).trans (le_add_of_nonneg_right dist_nonneg)
    rw [min_eq_right v,add_comm]
    exact (min_le_right ..).trans (dist_triangle ..)
  unfold offer
  linarith only [mul_le_mul_of_nonneg_left a p]

theorem minor_dist (p : 0 ≤ C) (z z' : Frame k D) :
    dist (minorant φ C z) (minorant φ C z') ≤ C * min 1 (dist z z') := by
  have b := minor_add (φ := φ) p z' z
  rw [dist_comm z' z] at b
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [minor_add (φ := φ) p z z',b]

/-- A bounded continuous function of the sampled data. A path used in the
infimum is charged for its own oscillation between the sampling times. -/
def envelope (D : ℕ) (φ : Observation k →ᵇ ℝ) (p : 0 ≤ C) : Frame k D →ᵇ ℝ :=
  let h : LipschitzWith ⟨C,p⟩ (minorant (D := D) φ C) :=
    LipschitzWith.of_dist_le_mul fun z z' =>
      (minor_dist p z z').trans (mul_le_mul_of_nonneg_left (min_le_right ..) p)
  BoundedContinuousFunction.mkOfBound ⟨_,h.continuous⟩ C fun z z' =>
    (minor_dist p z z').trans ((mul_le_mul_of_nonneg_left (min_le_left ..) p).trans_eq (mul_one _))

theorem mesh_scale (h : LipschitzWith L φ) (c : (L:ℝ) ≤ C) (b : 2*‖φ‖ ≤ C)
    (x y : Observation k) : φ x - φ y ≤ C * min 1 (dist x y) := by
  rcases le_total 1 (dist x y) with v|v
  · rw [min_eq_left v,mul_one]
    have i := φ.norm_coe_le_norm x
    have j := φ.norm_coe_le_norm y
    rw [Real.norm_eq_abs] at i j
    linarith only [b,(abs_le.mp i).2,(abs_le.mp j).1]
  rw [min_eq_right v]
  refine (le_abs_self _).trans ?_
  rw [← Real.dist_eq]
  exact (h.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right c dist_nonneg)

theorem envelope_bound (h : LipschitzWith L φ) (c : (L:ℝ) ≤ C) (b : 2*‖φ‖ ≤ C)
    (p : 0 ≤ C) (d : 0 < D) (x : Observation k) :
    |φ x - envelope D φ p (mesh k D x)| ≤ C * osc D x := by
  change |φ x - minorant φ C (mesh k D x)| ≤ _
  rw [abs_le]
  constructor
  · have e := minor_le (φ := φ) p (mesh k D x) x
    rw [offer,dist_self,min_eq_right zero_le_one,add_zero] at e
    linarith only [e]
  rw [sub_le_comm]
  apply le_ciInf
  intro y
  have e := (mesh_scale h c b x y).trans (mul_le_mul_of_nonneg_left (clipped_dist d x y) p)
  unfold offer
  linarith only [e]

end ArcRoot

end PD3
