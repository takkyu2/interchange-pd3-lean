module

public import PD3.PinMass

/-!
Allow the number of test sites to grow after the parameters in the
continuation argument have been fixed. A void probability, not a union
bound for the entire test, pays for removing the auxiliary pins.
-/

@[expose] public section
noncomputable section
open Classical Finset Function

namespace Toth34.Deck
open Readers Route

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  [Nonempty X] (D : Deck I X) (a : Levels) (sp : Finset X → Prop)

theorem continuation_above (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : D.OnePoint a sp)
    {N : ℝ} (hn : a.N₀ ≤ N) (hv : N ≤ vol X) : D.q a N < a.δ / 8 := by
  by_contra! h
  have hc : Continuous (D.q a) := continuous_pins _ _
  have he : a.δ/8 ∈ Set.Icc (D.q a (vol X)) (D.q a N) :=
    ⟨by rw [D.all_pinned]; linarith [a.pos],h⟩
  obtain ⟨v,⟨hv₁,hv₂⟩,e⟩ := intermediate_value_Icc' hv hc.continuousOn he
  exact (D.improve a sp size few one v (hn.trans hv₁) hv₂ e.le).ne e

/-- The trigger size in the continuation proof is unrelated to the cardinality
of the new test. The extra deterministic pins E may be arbitrary. -/
theorem sparse_miss (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : D.OnePoint a sp)
    {N : ℝ} (hn : a.N₀ ≤ N) (hv : N ≤ vol X)
    (T : Finset X) (ht : sp T) (hk : Levels.count T.card a.δ ≤ N)
    (E : Finset (I × X)) :
    (pinLaw X D.first N).E (fun R => D.clock.prob
      (fun w => T ⊆ slice D.first (D.openSet (E ∪ R) w))) ≤ (a.δ/2)^T.card := by
  by_cases ne : T.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,pow_zero]
    exact (Law.mono _ (g := fun _ => 1) (fun _ => (Law.prob_mem _ _).2)).trans_eq
      (Law.const _ _)
  have hq := (D.continuation_above a sp size few one hn hv).le
  have hi := D.bootstrap a sp size one N hq
  obtain ⟨A,hA⟩ := thin_pins X D.first (K := Levels.count T.card a.δ) (div_nonneg (by positivity) a.pos.le) (size T ht) hk hv
  have h := one E D.first T a.δ A ht ne le_rfl a.δ_le
  dsimp only at h
  rw [hA] at h
  have hbad : (pinLaw X D.first N).E (fun R => D.clock.prob
      (fun w => ¬ D.Good a (E ∪ face D.first T ∪ R) w)) ≤ a.δ / 8 := by
    refine le_trans ?_ hq
    exact Law.mono _ fun R => Law.prob_mono _ fun w => mt (D.good_mono subset_union_right)
  have r := D.miss_bound _ _ _ ⟨_,pin_marks _ _⟩ (h hbad fun U => hi _)
  rw [card_face] at r
  simp only [Wiring.miss,face_sub] at r
  exact r

theorem avoid_price {N : ℝ} (hn : 0 ≤ N) (hv : N ≤ vol X)
    (T : Finset X) (t : ℕ) (ht : (t:ℝ)*N ≤ vol X/2)
    (w : I → Bool) (hw : ∀ x ∈ T, (D.companions w x).card ≤ t) :
    (1/2:ℝ)^T.card ≤ (pinLaw X D.first N).prob
      (fun R => T ⊆ slice D.first (D.openSet R w)) := by
  let U := T.biUnion (D.companions w)
  have ku : U.card ≤ t * T.card := by
    rw [mul_comm]
    exact card_biUnion_le_card_mul _ _ _ hw
  have p₀ := div_nonneg hn (vol_pos X).le
  have p₁ : N / vol X ≤ 1 := (div_le_one_of_le₀ hv (vol_pos X).le)
  have h : 1/2 ≤ (1 - N/vol X)^t := by
    have j := one_add_mul_le_pow (show (-2:ℝ) ≤ -(N / vol X) by linarith) t
    have l : (t:ℝ)*(N / vol X) ≤ 1/2 := by
      rw [←mul_div_assoc,div_le_iff₀ (vol_pos X)]
      linarith
    rw [sub_eq_add_neg]
    linarith
  refine (pow_le_pow_left₀ (by norm_num) h _).trans ?_
  rw [← pow_mul,Law.prob,pin_E]
  refine (pow_le_pow_of_le_one (sub_nonneg.mpr p₁) (sub_le_self _ p₀) ku).trans ?_
  rw [← choose_void p₀ p₁ U]
  apply Law.prob_mono
  intro A ha x hx
  rw [in_slice,openSet,mem_dead]
  rintro ⟨k,hk⟩
  obtain ⟨y,hy,e⟩ := mem_image.mp hk
  exact disjoint_left.mp ha (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
    ⟨mem_univ _,k+1,e.symm⟩⟩) hy

theorem sparse_short (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : D.OnePoint a sp)
    {N : ℝ} (hn : a.N₀ ≤ N) (hv : N ≤ vol X)
    (T : Finset X) (ht : sp T) (hk : Levels.count T.card a.δ ≤ N)
    (t : ℕ) (hc : (t:ℝ)*N ≤ vol X/2) :
    D.clock.prob (fun w => ∀ x ∈ T, (D.companions w x).card ≤ t) ≤ a.δ^T.card := by
  have a1 := D.sparse_miss a sp size few one hn hv T ht hk ∅
  simp only [empty_union,Law.prob] at a1
  rw [Law.swap] at a1
  apply le_of_mul_le_mul_right _ (pow_pos (show (0:ℝ) < 1/2 by norm_num) T.card)
  rw [←mul_pow,← div_eq_mul_one_div,Law.prob,← Law.mul_const]
  refine le_trans ?_ a1
  apply Law.mono
  intro w
  by_cases h : ∀ x ∈ T, (D.companions w x).card ≤ t
  · rw [ind_true h,one_mul]
    exact D.avoid_price (a.N_pos.le.trans hn) hv T t hc w h
  rw [ind_false h,zero_mul]
  exact (Law.prob_mem _ _).1

end Toth34.Deck
