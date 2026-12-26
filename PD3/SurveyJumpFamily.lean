module

public import PD3.SurveyJumpHeat

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

open Probe.Layout
variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}
variable {t d : ℕ} {W : Finset X}
variable {Y : Finset (I × X)} {f : I → ℝ}
variable {ι : Type} [Fintype ι] {Z : ι → X → ℝ}

theorem jump_assembled (D : Survey I X) (f : I → ℝ) (i : I)
    (g : ∀ x, ∑ j, Z j x ^ 2 ≤ 1) :
    jumpAt D (assembled D f Z) i ^ 2 ≤ ∑ j, jumpAt D (D.response f (Z j)) i ^ 2 := by
  unfold jumpAt assembled
  simp only [← sum_sub_distrib,← mul_sub]
  exact mix_scalar _ _ (g _)

include v
variable (g : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)
include g

theorem assembled_sum (f : I → ℝ) :
    ∑ i ∈ freeHits D, jumpAt D (assembled D f Z) i ^ 2 ≤ (4/low) * D.familyWork f Z := by
  refine (sum_le_sum fun i _ => jump_assembled D f i g).trans ?_
  rw [sum_comm,familyWork,mul_sum]
  exact sum_le_sum fun i _ => jump_sum v _

theorem jump_square (b : ∀ i, |f i| ≤ 1) :
    freeJump D f Z ^ 2 ≤ (K*(4/low))*vol X*D.familyWork f Z := by
  have y : (∑ i ∈ freeHits D, f i ^ 2) ≤ K * vol X := by
    refine (sum_le_card_nsmul _ _ (1:ℝ) fun i _ => ?_).trans ?_
    · simpa using pow_le_pow_left₀ (abs_nonneg _) (b i) 2
    rw [nsmul_eq_mul,mul_one]
    exact hit_bound v
  have z := v.bound
  exact (sum_mul_sq_le_sq_mul_sq (freeHits D) f (jumpAt D (assembled D f Z))).trans
    ((mul_le_mul y (assembled_sum v g f) (sum_nonneg fun _ _ => sq_nonneg _)
      (by unfold vol; positivity)).trans_eq (by ring))

end Layout

end Survey
end Gap

end PD3
