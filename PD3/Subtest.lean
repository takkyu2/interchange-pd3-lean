module

public import PD3.SparseTest

/-! Simultaneous tests on a subset of inputs in the full pin experiment. -/

@[expose] public section
noncomputable section
open Classical Finset Function
namespace Toth34
open Readers Ports Route
namespace Wiring

variable {G S : Type*} [DecidableEq S] [DecidableEq G] [Fintype S] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool) (q : S → Law Bool) (T U : Finset S)

/-- A mark at the target is a failure, including when the target is itself tested. -/
def success (M : Law (Finset S)) : ℝ :=
  M.E fun R => (joint p).prob fun w => ∀ x ∈ U, c.hits (T ∪ R) (T \ R) w x

theorem subset_power (hu : U ⊆ T) :
    c.success p T U (marks q) ≤
      ((c.testMean p ∅ T (marks q) * T.card) / U.card) ^ U.card := by
  let H := joint (Sum.elim p q)
  have ht : U.image core ⊆ cuts T := (image_subset_image hu).trans subset_union_left
  have hc : (U.image core).card = U.card := card_image_of_injective _ Sum.inl_injective
  have h := (attach c).power_test (cuts T) (Sum.elim p q) ht (T.image core)
  rw [hc,sum_image (show Set.InjOn (@core S) ↑U from Sum.inl_injective.injOn)] at h
  have a : c.success p T U (marks q) ≤ H.prob
      (fun w => ∀ x ∈ U.image core, (attach c).hits (cuts T) (T.image core) w x) := by
    unfold success Law.prob
    rw [marks_E,← split_joint p q
      (fun w r => ind (∀ x ∈ U, c.hits (T ∪ selected r) (T \ selected r) w x))]
    apply Law.mono
    intro w
    apply ind_mono
    intro he y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hits_iff c _ _ (hu hx)).mpr (he x hx)
  refine (a.trans h).trans (pow_le_pow_left₀ (div_nonneg
    (sum_nonneg fun _ _ => (Law.prob_mem _ _).1) (Nat.cast_nonneg _)) ?_ _)
  unfold testMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases ne : T.Nonempty
  case neg =>
    have e := not_nonempty_iff_eq_empty.mp ne
    have t : U = ∅ := Subset.antisymm (hu.trans (by rw [e])) (empty_subset _)
    simp [t,e]
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr ne).ne')]
  refine (sum_le_sum_of_subset_of_nonneg (f := fun x => H.prob
      (fun w => (attach c).hits (cuts T) (T.image core) w (core x))) hu
      (fun _ _ _ => (Law.prob_mem _ _).1)).trans ?_
  simp only [empty_union]
  apply sum_le_sum
  intro x hx
  unfold Law.prob
  rw [marks_E,← split_joint p q
    (fun w r => ind (c.hits (T ∪ selected r) T w x))]
  apply Law.mono
  intro w
  apply ind_mono
  intro he
  exact image_subset_image sdiff_subset ((hits_iff c _ _ hx).mp he)

end Wiring
namespace Deck
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  [Nonempty X] (D : Deck I X) (a : Levels) (sp : Finset X → Prop)

theorem sparse_mean (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : D.OnePoint a sp)
    {N : ℝ} (hn : a.N₀ ≤ N) (hv : N ≤ vol X)
    (T : Finset X) (ht : sp T) (hk : Levels.count T.card a.δ ≤ N) :
    D.c.testMean D.law ∅ (face D.first T) (pinLaw X D.first N) ≤ a.δ/2 := by
  by_cases ne : T.Nonempty
  case neg =>
    simp [Wiring.testMean,not_nonempty_iff_eq_empty.mp ne,face]
    exact half_pos a.pos |>.le
  have hq := (D.continuation_above a sp size few one hn hv).le
  have hi := D.bootstrap a sp size one N hq
  obtain ⟨A,hA⟩ := thin_pins X D.first (K := Levels.count T.card a.δ) (div_nonneg (by positivity) a.pos.le) (size T ht) hk hv
  have h := one ∅ D.first T a.δ A ht ne le_rfl a.δ_le
  dsimp only at h
  rw [hA] at h
  have hbad : (pinLaw X D.first N).E (fun R => D.clock.prob
      (fun w => ¬ D.Good a (∅ ∪ face D.first T ∪ R) w)) ≤ a.δ / 8 := by
    refine le_trans ?_ hq
    exact Law.mono _ fun R => Law.prob_mono _ fun w => mt (D.good_mono subset_union_right)
  exact h hbad fun U => hi _

theorem sparse_subtest (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : D.OnePoint a sp)
    {N : ℝ} (hn : a.N₀ ≤ N) (hv : N ≤ vol X)
    (T : Finset X) (ht : sp T) (hk : Levels.count T.card a.δ ≤ N)
    (U : Finset X) (hu : U ⊆ T) :
    D.c.success D.law (face D.first T) (face D.first U) (pinLaw X D.first N) ≤
      ((a.δ/2 * T.card) / U.card) ^ U.card := by
  have u := D.sparse_mean a sp size few one hn hv T ht hk
  have p : 0 ≤ D.c.testMean D.law ∅ (face D.first T) (pinLaw X D.first N) :=
    div_nonneg (sum_nonneg fun _ _ => Law.nonneg_E _ fun _ => (Law.prob_mem _ _).1)
      (Nat.cast_nonneg _)
  rw [pin_marks] at u p ⊢
  have h := D.c.subset_power D.law (field D.first N) (face D.first T) (face D.first U)
    (image_subset_image hu)
  rw [card_face,card_face] at h
  exact h.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) _)
end Deck
end Toth34
