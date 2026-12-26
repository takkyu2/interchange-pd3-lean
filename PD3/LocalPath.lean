module

public import PD3.Link

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


variable (C : Chart 3 N G) (u : I × X → ℝ)

def nearby (G : Ground X) (r : ℕ) (x : X) :=
  ∑ y ∈ ball G x r, D.flux u y

omit [Fintype X] in
theorem flux_nonneg (x : X) : 0 ≤ D.flux u x :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem nearby_nonneg (G : Ground X) (r : ℕ) (x : X) :
    0 ≤ D.nearby u G r x := sum_nonneg fun y _ => D.flux_nonneg u y

theorem local_path {x : X} {z : I × X} {n : ℕ}
    (w : ∀ i < n, G.dist x (D.truePerm^[i] z).2 ≤ r) :
    |u (D.truePerm^[n] z) - u z| ≤ D.nearby u G r x := by
  let Z := fun a => a = D.truePerm^[n] z
  have e : ∃ k, Z (D.truePerm^[k] z) := ⟨n,rfl⟩
  let k := Nat.find e
  have q : D.truePerm^[k] z = D.truePerm^[n] z := Nat.find_spec e
  have m : k ≤ n := Nat.find_min' e rfl
  have a := segment_inj D.truePerm z Z k q fun _ l => Nat.find_min e l
  rw [← q]
  refine (segment_var D.truePerm u z k).trans ?_
  rw [← sum_image (f := fun t => |u (D.truePerm t) - u t|) a]
  have s : (range k).image (fun i => D.truePerm^[i] z) ⊆ univ ×ˢ ball G x r := by
    intro p hp
    obtain ⟨i,b,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _,mem_ball.mpr (w i ((mem_range.mp b).trans_le m))⟩
  refine (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => abs_nonneg _)).trans_eq ?_
  rw [sum_product,sum_comm]
  rfl

include C in
theorem nearby_sum (r : ℕ) :
    ∑ x, (D.nearby u G r x)^2 ≤ (size r)^2 * ∑ x, (D.flux u x)^2 := by
  let w := fun x => (D.flux u x)^2
  have t (x : X) : (D.nearby u G r x)^2 ≤ size r * toll G r w x := by
    have m := sum_mul_sq_le_sq_mul_sq (ball G x r) (fun _ => (1:ℝ)) (D.flux u)
    simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at m
    have k : ((ball G x r).card:ℝ) ≤ size r := by unfold size; exact_mod_cast C.ball_card x r
    have a : ∑ y ∈ ball G x r, (D.flux u y)^2 = toll G r w x := by
      unfold toll ball
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      rw [C.symm y x]
      simp [ind,w]
    rw [← a]
    exact m.trans (mul_le_mul_of_nonneg_right k (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum fun x _ => t x).trans ?_
  rw [← mul_sum,pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left (toll_bound C r w (fun _ => sq_nonneg _))
    (by unfold size; positivity)


end Probe
end Gap

end PD3
