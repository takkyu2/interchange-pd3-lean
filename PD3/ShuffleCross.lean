module

public import PD3.ShuffleStop

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace MaxBlock
open Marks Blocks Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {S A B C : Finset I}
  {w : I → ℝ} {σ τ : Perm I} {f : Perm I → ℝ} {i j : I} {ε : ℝ}

variable {F : Finset (Finset I)}

def nested (F : Finset (Finset I)) :=
  ∀ B ∈ F, ∀ C ∈ F, B ⊆ C ∨ C ⊆ B

def crosses (F : Finset (Finset I)) (w : I → ℝ) (ε : ℝ) (σ : Perm I) :=
  ∃ B ∈ F, ε < |pay w B σ|

def firstHit (F : Finset (Finset I)) (w : I → ℝ) (ε : ℝ) (B : Finset I) (σ : Perm I) :=
  ε < |pay w B σ| ∧ ∀ C ∈ F, C ⊂ B → |pay w C σ| ≤ ε

omit [Fintype I] [DecidableEq I] in
theorem adapted (F : Finset (Finset I)) (w : I → ℝ) (ε : ℝ) (B : Finset I) :
    watches B (fun σ => ind (firstHit F w ε B σ)) := by
  intro σ τ h
  have e (C : Finset I) (a : C ⊂ B) : pay w C σ = pay w C τ :=
    pay_eq (fun i m => h i (a.1 m)) _
  apply congrArg ind
  unfold firstHit
  rw [pay_eq h]
  exact propext (and_congr_right' (forall_congr' fun C => forall_congr' fun _ =>
    forall_congr' fun a => by rw [e C a]))

omit [Fintype I] [DecidableEq I] in
theorem first_unique (n : nested F) (b : B ∈ F) (c : C ∈ F)
    (i : firstHit F w ε B σ) (j : firstHit F w ε C σ) :
    B = C := by
  have z {B C : Finset I} (b : B ∈ F)
      (i : firstHit F w ε B σ) (j : firstHit F w ε C σ) (a : B ⊆ C) : B = C := by
    by_contra e
    exact i.1.not_ge (j.2 B b ⟨a,fun v => e (Subset.antisymm a v)⟩)
  rcases n B b C c with a|a
  · exact z b i j a
  exact (z c j i a).symm

omit [Fintype I] [DecidableEq I] in
theorem has_first (h : crosses F w ε σ) : ∃ B ∈ F, firstHit F w ε B σ := by
  have d : (F.filter fun C => ε < |pay w C σ|).Nonempty :=
    let ⟨B,b,q⟩ := h; ⟨B,mem_filter.mpr ⟨b,q⟩⟩
  obtain ⟨B,v,m⟩ := exists_min_image _ card d
  obtain ⟨k,l⟩ := mem_filter.mp v
  refine ⟨B,k,l,fun C c a => not_lt.mp (fun o => ?_)⟩
  exact (card_lt_card a).not_ge (m C (mem_filter.mpr ⟨c,o⟩))

omit [Fintype I] [DecidableEq I] in
theorem stop_sum (n : nested F) (w : I → ℝ) (ε : ℝ) (σ : Perm I) :
    ∑ B ∈ F, ind (firstHit F w ε B σ) = ind (crosses F w ε σ) := by
  by_cases h : crosses F w ε σ
  · obtain ⟨C,c,v⟩ := has_first h
    rw [sum_eq_single_of_mem C c,ind_true v,ind_true h]
    exact fun B b e => ind_false fun i => e (first_unique n b c i v)
  rw [ind_false h]
  exact sum_eq_zero fun B b => ind_false (fun i => h ⟨B,b,i.1⟩)


/-- Maximal inequality for an arbitrary nested family of positions, up to
half the population. The terminal set need not itself belong to F. -/
theorem maximal (x : ∑ i ∈ S, w i = 0) (a : A ⊆ S)
    (q : 0 < (S.card:ℝ)) (d : 2*(A.card:ℝ) ≤ S.card)
    (n : nested F) (b : ∀ B ∈ F, B ⊆ A) (p : 0 ≤ ε) :
    ε^4 * (shuffle S).E (fun σ => ind (crosses F w ε σ)) ≤
      32 * (shuffle S).E (fun σ => pay w A σ ^ 4) := by
  let H (B : Finset I) (σ : Perm I) := ind (firstHit F w ε B σ)
  have e (B : Finset I) (t : B ∈ F) :
      ε^4 * (shuffle S).E (H B) ≤ 32 * (shuffle S).E (fun σ => H B σ * pay w A σ ^ 4) := by
    refine le_trans ?_ (endpoint_test x (b B t) a q d (adapted F w ε B)
      (fun _ => (ind_mem _).1))
    rw [← Law.const_mul]
    apply Law.mono
    intro σ
    unfold H
    by_cases j : firstHit F w ε B σ
    · rw [ind_true j,mul_one,one_mul]
      simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ p j.1.le 4
    rw [ind_false j,mul_zero,zero_mul]
  have u := sum_le_sum e
  rw [← mul_sum,← mul_sum,← Law.sum,← Law.sum] at u
  simp only [H,← sum_mul,stop_sum n] at u
  refine u.trans (mul_le_mul_of_nonneg_left (Law.mono _ fun σ => ?_) (by norm_num))
  exact mul_le_of_le_one_left (by positivity) (ind_mem _).2

end MaxBlock

end PD3
