module

public import PD3.PinnedMean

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

variable {T : ℕ}

def combine (G : Ground X) (T : ℕ) (f : X → X → ℝ) (y : X) :=
  ∑ x, weight G T x y * f x y

def localMass (G : Ground X) (T : ℕ) (f : X → X → ℝ) :=
  ∑ x, ∑ y ∈ ball G x T, f x y ^ 2

include C in
omit [DecidableEq X] in
theorem columns (b : 0 < T) (e : 2*(T-1) < N) (y : X) :
    ∑ x, weight G T x y ^ 2 ≤ 1 / (T:ℝ) := by
  have h (x) : weight G T x y ^ 2 ≤ (1/(T:ℝ)^2)*weight G T y x := by
    rw [weight_symmetric C T y x,pow_two]
    exact mul_le_mul_of_nonneg_right (weight_bound b ..).2 (weight_bound b ..).1
  refine (sum_le_sum (s := univ) fun x _ => h x).trans_eq ?_
  have p := mass_pos b
  simp only [← mul_sum,weight,peak_mass C _ e,coef]
  field_simp

include C in
omit [DecidableEq X] in
theorem local_swap (f : X → X → ℝ) (T : ℕ) :
    ∑ y, ∑ x ∈ ball G y T, f x y ^ 2 = localMass G T f := by
  simp only [ball,sum_filter,localMass]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [C.symm]

include C in
omit [DecidableEq X] in
theorem sum_combine (f : X → X → ℝ) (b : 0 < T) (e : 2*(T-1) < N) :
    ∑ y, combine G T f y ^ 2 ≤ (1/T:ℝ) * localMass G T f := by
  rw [← local_swap C,mul_sum]
  apply sum_le_sum
  intro y _
  have q : combine G T f y = ∑ x ∈ ball G y T, weight G T x y * f x y := by
    refine (sum_subset (subset_univ _) (fun x _ d => ?_)).symm
    rw [mem_ball,C.symm y x] at d
    rw [weight_off (not_le.mp d).le,zero_mul]
  rw [q]
  exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (columns C b e y)) (sum_nonneg fun _ _ => sq_nonneg _))

include C in
omit [DecidableEq X] in
theorem slopes (b : 0 < T) {e : Bond X} (l : e ∈ G.edges) :
    ∑ x ∈ ball G e.y T, (weight G T x e.x - weight G T x e.y)^2 ≤
      27 / (T:ℝ)^3 := by
  have c : (ball G e.y T).card ≤ 27*T^3 := by
    refine (C.ball_card _ _).trans ?_
    rw [show 27 = 3^3 by decide,← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  refine (sum_le_card_nsmul _ _ ((1/(T:ℝ)^3)^2) ?_).trans ?_
  · intro x _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (weight_slope b x l) 2
  rw [nsmul_eq_mul]
  have y : ((ball G e.y T).card:ℝ) ≤ 27*T^3 := by exact_mod_cast c
  exact (mul_le_mul_of_nonneg_right y (sq_nonneg _)).trans_eq (by field_simp)

end Tent
end Gap

end PD3
