module

public import PD3.PermPair

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Stein
open Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
  {c : I → I → ℝ} {R t v : ℝ}

def score (c : I → I → ℝ) (σ : Perm I) := ∑ i, c i (σ i)

def jump (c : I → I → ℝ) (σ : Perm I) (i j : I) :=
  c i (σ j) - c i (σ i) + (c j (σ i) - c j (σ j))

theorem score_diff (c : I → I → ℝ) (σ : Perm I) (i j : I) :
    score c (σ * swap i j) - score c σ = jump c σ i j := by
  by_cases e : i = j
  · simp [e,jump,score]
  rw [score,score,← sum_sub_distrib]
  rw [← sum_subset (subset_univ ({i,j} : Finset I))]
  · simp [jump,e]; ring
  intro k _ h
  simp only [mem_insert,mem_singleton,not_or] at h
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne h.1 h.2,sub_self]

omit [Fintype I] [DecidableEq I] in
theorem jump_bound (h : ∀ i j, |c i j| ≤ R) (σ : Perm I) (i j : I) :
    |jump c σ i j| ≤ 4*R := by
  exact (abs_add_le ..).trans ((add_le_add
    ((abs_sub ..).trans (add_le_add (h ..) (h ..)))
    ((abs_sub ..).trans (add_le_add (h ..) (h ..)))).trans_eq (by ring))

theorem score_pin (h : ∀ i j, |c i j| ≤ R) (i j : I) (τ σ : Perm I) :
    |score c (fixPair i j τ σ) - score c σ| ≤ 8*R := by
  refine (abs_sub_le _ (score c (fixOne i τ σ)) _).trans ?_
  rw [fixPair,fixOne,score_diff,fixOne,score_diff]
  exact (add_le_add (jump_bound h ..) (jump_bound h ..)).trans_eq (by ring)

omit [DecidableEq I] in
theorem total_jump (h : ∑ i, ∑ j, c i j = 0) (σ : Perm I) :
    ∑ i, ∑ j, jump c σ i j = -(2 * (Fintype.card I:ℝ)) * score c σ := by
  have x : ∑ i, ∑ j, (c i (σ j) - c i (σ i)) = -(Fintype.card I:ℝ) * score c σ := by
    simp only [sum_sub_distrib,Equiv.sum_comp σ,sum_const,card_univ,nsmul_eq_mul,h,← mul_sum,
      score,neg_mul,zero_sub]
  unfold jump
  simp only [sum_add_distrib]
  rw [x,sum_comm (f := fun i j => c j (σ i) - c j (σ j)),x]
  ring


theorem reversed (c : I → I → ℝ) (F : ℝ → ℝ) (i j : I) :
    (draw I).E (fun σ => jump c σ i j * (F (score c (σ * swap i j)) - F (score c σ))) =
      (-2) * (draw I).E (fun σ => jump c σ i j * F (score c σ)) := by
  have e (σ : Perm I) : jump c (σ * swap i j) i j = -jump c σ i j := by
    simp only [jump,Perm.mul_apply,swap_apply_left,swap_apply_right]
    ring
  have h := right (swap i j) (fun σ => jump c σ i j * F (score c σ))
  simp only [e,neg_mul,Law.neg] at h
  simp only [mul_sub,Law.sub]
  linarith only [h]

theorem exchange (h : ∑ i, ∑ j, c i j = 0) (F : ℝ → ℝ) :
    ∑ i, ∑ j, (draw I).E (fun σ =>
      jump c σ i j * (F (score c (σ * swap i j)) - F (score c σ))) =
    (4 * (Fintype.card I:ℝ)) * (draw I).E (fun σ => score c σ * F (score c σ)) := by
  simp only [reversed,← mul_sum,← Law.sum,← sum_mul,total_jump h,mul_assoc,Law.const_mul]
  ring

def second (c : I → I → ℝ) := (draw I).E (fun σ => score c σ ^ 2)

theorem second_nn (c : I → I → ℝ) : 0 ≤ second c := Law.nonneg_E _ fun _ => sq_nonneg _

theorem jump_square (h : ∑ i, ∑ j, c i j = 0) :
    ∑ i, ∑ j, (draw I).E (fun σ => jump c σ i j ^ 2) =
      (4 * (Fintype.card I:ℝ)) * second c := by
  simpa only [score_diff,← pow_two,second] using exchange h (fun x => x)


end Stein

end PD3
