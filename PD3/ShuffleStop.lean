module

public import PD3.OrbitMix
public import PD3.PermFourth

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace MaxBlock
open Marks Blocks Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {S A B C : Finset I}
  {w : I → ℝ} {σ τ : Perm I} {f : Perm I → ℝ} {i j : I} {ε : ℝ}

/-- Total of the real entries in the indicated positions after one shuffle. -/
def pay (w : I → ℝ) (B : Finset I) (σ : Perm I) := ∑ i ∈ B, w (σ i)

def watches (B : Finset I) (f : Perm I → ℝ) :=
  ∀ σ τ : Perm I, (∀ i ∈ B, σ i = τ i) → f σ = f τ

omit [Fintype I] [DecidableEq I] in
theorem pay_eq (h : ∀ i ∈ B, σ i = τ i) (w : I → ℝ) : pay w B σ = pay w B τ :=
  sum_congr rfl fun i a => congrArg w (h i a)

theorem unseen (h : watches B f) (a : i ∈ S \ B) (b : j ∈ S \ B) (w : I → ℝ) :
    (shuffle S).E (fun σ => f σ * w (σ i)) = (shuffle S).E (fun σ => f σ * w (σ j)) := by
  obtain ⟨u,v⟩ := mem_sdiff.mp a
  obtain ⟨x,y⟩ := mem_sdiff.mp b
  have t : (swap i j).support ≤ S := by
    intro l hl
    by_cases z : l ∈ S
    · exact z
    exact False.elim (Perm.mem_support.mp hl (swap_apply_of_ne_of_ne
      (ne_of_mem_of_not_mem u z).symm (ne_of_mem_of_not_mem x z).symm))
  rw [← symmetric_mean S (fun σ => f σ * w (σ j)) t]
  refine Law.congr _ fun σ => ?_
  have l : f σ = f (σ * swap i j) := by
    refine h _ _ (fun k hk => ?_)
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk v)
      (ne_of_mem_of_not_mem hk y)]
  rw [← l,Perm.mul_apply,swap_apply_right]

theorem remainder (x : ∑ i ∈ S, w i = 0) (b : B ⊆ S) (f : Perm I → ℝ) :
    ∑ i ∈ S \ B, (shuffle S).E (fun σ => f σ * w (σ i)) =
      -(shuffle S).E (fun σ => f σ * pay w B σ) := by
  rw [← Law.sum,eq_neg_iff_add_eq_zero,← Law.add,← Law.const (shuffle S) 0]
  refine shuffle_congr fun σ h => ?_
  rw [← mul_sum,← mul_add,pay,sum_sdiff b,
    ← sum_image σ.injective.injOn,in_image h,x,mul_zero]

theorem continuation (x : ∑ i ∈ S, w i = 0) (b : B ⊆ A) (a : A ⊆ S)
    (h : watches B f) :
    ((S.card:ℝ) - B.card) * (shuffle S).E (fun σ => f σ * pay w A σ) =
      ((S.card:ℝ) - A.card) * (shuffle S).E (fun σ => f σ * pay w B σ) := by
  let F := fun i => (shuffle S).E fun σ => f σ * w (σ i)
  have e : (∑ _i ∈ S \ B, ∑ j ∈ S \ A, F j) = ∑ _j ∈ S \ A, ∑ i ∈ S \ B, F i := by
    rw [sum_comm]
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    exact unseen h (sdiff_subset_sdiff Subset.rfl b hj) hi w
  unfold F at e
  rw [sum_const, sum_const, nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset (b.trans a),
    card_sdiff_of_subset a,Nat.cast_sub (card_le_card (b.trans a)),Nat.cast_sub (card_le_card a),
    remainder x a,remainder x (b.trans a),mul_neg,mul_neg,neg_inj] at e
  exact e


theorem cubic (x y : ℝ) : 4*(x^3*y) ≤ x^4 + 32*y^4 := by
  linarith only [sq_nonneg (x^2-4*x*y),sq_nonneg (x^2-8*y^2)]

theorem endpoint_test (x : ∑ i ∈ S, w i = 0) (b : B ⊆ A) (a : A ⊆ S)
    (q : 0 < (S.card:ℝ)) (d : 2*(A.card:ℝ) ≤ S.card)
    (h : watches B f) (p : ∀ σ, 0 ≤ f σ) :
    (shuffle S).E (fun σ => f σ * pay w B σ ^ 4) ≤
      32 * (shuffle S).E (fun σ => f σ * pay w A σ ^ 4) := by
  let H := fun σ => f σ * pay w B σ ^ 3
  have t : watches B H := fun σ τ z => by unfold H; rw [h σ τ z,pay_eq z]
  let U := shuffle S
  let X := U.E (fun σ => f σ * pay w B σ ^ 4)
  let Y := U.E (fun σ => H σ * pay w A σ)
  have u : 0 ≤ X := Law.nonneg_E _ fun σ => mul_nonneg (p σ) (by positivity)
  have e : ((S.card:ℝ) - B.card) * Y = ((S.card:ℝ) - A.card)*X := by
    refine (continuation x b a t).trans ?_
    exact congrArg (_ * ·) (Law.congr _ fun σ => by unfold H; ring)
  have l : 0 < (S.card:ℝ) - B.card := by
    have : (B.card:ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card b)
    linarith
  have z : X ≤ 2*Y := by
    apply le_of_mul_le_mul_left _ l
    rw [mul_left_comm _ 2,e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [d,Nat.cast_nonneg (α := ℝ) B.card]) u
  have v : 4*Y ≤ X + 32 * U.E (fun σ => f σ * pay w A σ ^ 4) := by
    unfold X Y H
    rw [← Law.const_mul,← Law.const_mul,← Law.add]
    apply Law.mono
    intro σ
    linarith only [mul_le_mul_of_nonneg_left (cubic (pay w B σ) (pay w A σ)) (p σ)]
  change X ≤ 32 * U.E (fun σ => f σ * pay w A σ ^ 4)
  linarith only [v,z]

end MaxBlock

end PD3
