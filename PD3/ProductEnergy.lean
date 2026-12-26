module

public import PD3.TentProduct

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

variable {T : ℕ} (f : X → X → ℝ)
include C

theorem edge_product (b : 0 < T) (u : 2*(T-1) < N) {e : Bond X} (l : e ∈ G.edges) :
    e.cost ∅ (combine G T f) ≤
      2 * (1/T:ℝ) * (∑ x, e.cost ∅ (f x)) +
      2 * (27/(T:ℝ)^3) * ∑ x ∈ ball G e.y T, f x e.y ^ 2 := by
  let v := fun x => weight G T x e.x
  let w := fun x => weight G T x e.x - weight G T x e.y
  let A := ∑ x, v x * (f x e.x - f x e.y)
  let B := ∑ x ∈ ball G e.y T, w x * f x e.y
  have q : B = ∑ x, w x * f x e.y := by
    apply sum_subset (subset_univ _)
    intro x _ a
    rw [mem_ball,C.symm e.y x] at a
    have h := (G.step x e l).2
    simp [w,weight_off (show T ≤ G.dist x e.x by omega),
      weight_off (show T ≤ G.dist x e.y by omega)]
  have g : combine G T f e.x - combine G T f e.y = A + B := by
    rw [q]
    unfold A combine v w
    rw [← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have a : A^2 ≤ (1/T:ℝ) * ∑ x, e.cost ∅ (f x) := by
    simp only [Bond.cost,notMem_empty,not_false_eq_true,and_self,↓reduceIte]
    exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul_of_nonneg_right (columns C b u e.x)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have t : B^2 ≤ 27/(T:ℝ)^3 * ∑ x ∈ ball G e.y T, f x e.y ^ 2 :=
    (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul_of_nonneg_right (slopes C b l)
      (sum_nonneg fun _ _ => sq_nonneg _))
  rw [Bond.cost,ite_eq_left (by simp),g]
  linarith only [a,t,sq_nonneg (A-B)]

theorem product_energy (b : 0 < T) (u : 2*(T-1) < N) :
    G.energy ∅ (combine G T f) ≤
      2 * (1/T:ℝ) * (∑ x, G.energy ∅ (f x)) +
      432 / (T:ℝ)^3 * localMass G T f := by
  let w := fun y => ∑ x ∈ ball G y T, f x y ^ 2
  have n (y) : 0 ≤ w y := sum_nonneg fun _ _ => sq_nonneg _
  have p : (∑ e ∈ G.edges, w e.y) ≤ 8 * localMass G T f := by
    rw [← local_swap C]
    exact (sum_le_sum (fun e _ => le_add_of_nonneg_left (n e.x))).trans
      (Probe.sum_ends G w n)
  refine (sum_le_sum (fun e l => edge_product C f b u l)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left p (show (0:ℝ) ≤ 2 * (27/(T:ℝ)^3) by positivity)).trans_eq
    (by ring)

end Tent
end Gap

end PD3
