module

public import PD3.OffDiagonal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


namespace Moving
variable {f : X → ℝ} {M : ℝ} {z : X}

include C in
theorem shell_square (n : ∀ x, 0 ≤ f x)
    (h : ∀ x, ((G.dist x z:ℝ)+1)*f x ≤ M) (t : ℕ) :
    ∑ x ∈ ball G z (2^t), f x ^ 2 ≤ 125*2^t*M^2 := by
  induction t with
  | zero =>
    have c : (ball G z (2^0)).card ≤ 125 :=
      (C.ball_card _ _).trans (by decide)
    refine (sum_le_card_nsmul _ _ (M^2) ?_).trans ?_
    · intro x _
      exact pow_le_pow_left₀ (n _) ((le_mul_of_one_le_left
        (n x) (by simp : (1:ℝ) ≤ (G.dist x z:ℝ)+1)).trans (h _)) _
    rw [nsmul_eq_mul,pow_zero (2:ℝ),mul_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (sq_nonneg _)
  | succ t ih =>
    let r := (2:ℕ)^t
    have a : 0 < r := by unfold r; positivity
    have p : 0 < (r:ℝ) := by positivity
    let T := ball G z (2*r) \ ball G z r
    have d : T.card ≤ 125*r^3 := by
      refine (card_le_card sdiff_subset).trans ((C.ball_card _ _).trans ?_)
      rw [show 125 = 5^3 by decide,← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have b : ∑ x ∈ T, f x^2 ≤ 125*r*M^2 := by
      refine (sum_le_card_nsmul _ _ ((M/r)^2) ?_).trans ?_
      · intro x hx
        have k := (mem_sdiff.mp hx).2
        rw [mem_ball,C.symm] at k
        apply pow_le_pow_left₀ (n _)
        rw [le_div_iff₀' p]
        exact (mul_le_mul_of_nonneg_right
          (show (r:ℝ) ≤ (G.dist x z:ℝ)+1 by exact_mod_cast (show r ≤ G.dist x z+1 by omega))
          (n _)).trans (h _)
      rw [nsmul_eq_mul]
      have e : (T.card:ℝ) ≤ 125*(r:ℝ)^3 := by exact_mod_cast d
      exact (mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans_eq (by field_simp)
    have e : ball G z r ⊆ ball G z (2*r) := fun x h =>
      mem_ball.mpr ((mem_ball.mp h).trans (by omega))
    rw [pow_succ' (2:ℕ),← sum_sdiff e,pow_succ' (2:ℝ)]
    rw [show (r:ℝ) = (2:ℝ)^t by unfold r; push_cast; rfl] at b
    exact (add_le_add b ih).trans_eq (by ring)

include C in
theorem square_sum (n : ∀ x, 0 ≤ f x) (h : ∀ x, ((G.dist x z:ℝ)+1)*f x ≤ M)
    (p : Top N j) :
    ∑ x, f x ^ 2 ≤ 1000*N*M^2 := by
  have a : (2:ℕ)^j ≤ N := by have := p.1; omega
  have g : ball G z (2^(j+3)) = univ := by
    refine eq_univ_of_forall fun x => mem_ball.mpr ((C.diameter _ _).trans ?_)
    rw [pow_add]
    have := p.2
    omega
  have e := shell_square C n h (j+3)
  rw [g,pow_add] at e
  refine e.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [show (2:ℝ)^j ≤ N by exact_mod_cast a]

end Moving
end Gap

end PD3
