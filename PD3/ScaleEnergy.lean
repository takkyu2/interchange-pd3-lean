module

public import PD3.ScaleAverage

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

include C in
theorem local_step (f : X → ℝ) (x : X) (b : 0 < r) (n : 2*(2*r-1) < N) :
    (r:ℝ) * (convolve G f r x - convolve G f (2*r) x)^2 ≤
      576*charge G ∅ f x (4*r) := by
  have d := compare C f (C.root x) n b (by omega) le_rfl
  have e := compare C f (C.root x) n (by omega) le_rfl (by omega)
  rw [C.repr,show 2*(2*r) = 4*r by omega] at d e
  push_cast at e
  have t := mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
    (sq_nonneg (convolve G f r x + convolve G f (2*r) x -
      2 * smooth C f (2*r-1) (C.root x)))
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
    (sq_nonneg (convolve G f (2*r) x - smooth C f (2*r-1) (C.root x)))
  linarith only [t,h,d,e]

include C in
theorem local_total (f : X → ℝ) (r : ℕ) :
    ∑ x, charge G ∅ f x r ≤ (2*r+1:ℝ)^3 * G.energy ∅ f := by
  unfold charge Ground.energy
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_mul,hits_sum]
  have d : (univ.filter fun y => G.dist y e.x ≤ r) = ball G e.x r := by
    ext y
    simp [C.symm y e.x]
  rw [d]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.ball_card _ _) (e.cost_nonneg ..)

include C in
theorem scale_energy (f : X → ℝ) (b : 0 < r) (n : 2*(2*r-1) < N) :
    ∑ x, (convolve G f r x - convolve G f (2*r) x)^2 ≤
      419904*(r:ℝ)^2*G.energy ∅ f := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => local_step C f x b n)).trans ?_
  rw [← mul_sum]
  have a := local_total C f (4*r)
  have k : (2*((4*r:ℕ):ℝ)+1)^3 ≤ (9*r:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast
      (show 2*(4*r)+1 ≤ 9*r by omega)) 3
  have l := mul_le_mul_of_nonneg_left
    (a.trans (mul_le_mul_of_nonneg_right k (G.nonneg ..))) (by norm_num : (0:ℝ) ≤ 576)
  exact l.trans_eq (by ring)

include C in
theorem contraction (f : X → ℝ) (b : 0 < r) (n : 2*(r-1) < N) :
    ∑ x, convolve G f r x ^ 2 ≤ ∑ x, f x ^ 2 := by
  have s : ∀ x, convolve G f r x ^ 2 ≤ convolve G (fun z => f z ^ 2) r x := by
    intro x
    have h := weighted_sq univ (peak G r x) f (fun y _ => (bounds ..).1)
    rw [peak_mass C x n] at h
    have q := mass_pos b
    unfold convolve
    rw [div_pow,div_le_div_iff₀ (by positivity) q]
    exact (mul_le_mul_of_nonneg_right h q.le).trans_eq (by ring)
  refine (sum_le_sum (s := univ) fun x _ => s x).trans_eq ?_
  have k (x) : convolve G (fun _ => 1) r x = 1 := by
    simp only [convolve,mul_one,peak_mass C x n,div_self (mass_pos b).ne']
  simpa only [mul_one,k] using pair C (fun z => f z^2) (fun _ => 1) r

end Tent
end Gap

end PD3
