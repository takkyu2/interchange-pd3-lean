module

public import Toth34.Mass

/-!
The same finite pin argument controls the *probability* of missing a fixed
positive fraction of the sites. Keep the moment order free. Here the cutoff
is measured in full periods, not individual gates.
-/

@[expose] public section
noncomputable section
open Classical Finset Function Toth34 Toth34.Readers

namespace PD3

def shortMass {X : Type} (V : Finset X) (π : X → X) (t : ℕ) : ℝ :=
  ((V.filter fun x => (orbitIn V π x).card ≤ t).card : ℝ) / V.card

theorem short_mem {X : Type} (V : Finset X) (π : X → X) (t : ℕ) :
    shortMass V π t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold shortMass
  refine ⟨by positivity, ?_⟩
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le ..)) (Nat.cast_nonneg _)

end PD3

namespace Toth34.Deck
open PD3

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  [Nonempty X] (D : Deck I X) (a : Levels) (sp : Finset X → Prop)

/-- Retain the full moment gain from the sampling and thinning proof. -/
theorem q_tail (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : D.OnePoint a sp)
    (hv : a.N₀ ≤ vol X) : D.q a a.N₀ ≤ 2 * (1 / 2 : ℝ) ^ a.m := by
  have hq := D.continuation a sp size few one hv
  let M := pinLaw X D.first a.N₀
  let Z (R : Finset (I × X)) (w : I → Bool) := slice D.first (D.openSet R w)
  have h : D.q a a.N₀ * (a.δ ^ a.m / 2) ≤
      M.E (fun R => D.clock.E fun w => (samples X a.m).E (sampleTest a sp (Z R w))) := by
    rw [q,← Law.mul_const]
    apply Law.mono
    intro R
    rw [Law.prob,← Law.mul_const]
    exact Law.mono _ fun w => sample_lower a sp few (Z R w)
  have e : D.q a a.N₀ * (a.δ ^ a.m / 2) ≤ (a.δ/2)^a.m := by
    refine h.trans ?_
    simp_rw [Law.swap D.clock (samples X a.m) (fun w => sampleTest a sp (Z _ w))]
    rw [Law.swap M (samples X a.m),← (samples X a.m).const ((a.δ/2)^a.m)]
    apply Law.mono
    intro f
    by_cases t : Eligible a sp (sampleSet f)
    · simp only [sampleTest,t,true_and]
      exact D.small_misses a sp size one a.N₀ le_rfl hv hq.le _ t.1 t.2
    simp [sampleTest,t]
    exact pow_nonneg (by linarith [a.pos]) _
  apply le_of_mul_le_mul_right _ (show 0 < a.δ ^ a.m / 2 from half_pos (pow_pos a.pos _))
  refine e.trans_eq ?_
  rw [show a.δ/2 = 1/2*a.δ by ring,mul_pow]
  ring

def smallFraction (t : ℕ) (w : I → Bool) : ℝ :=
  ((univ.filter fun x => (D.companions w x).card ≤ t).card : ℝ) / vol X

/-- Pins are sampled *after* fixing the clock. Only the short cycles can
contribute to the loss measured here. -/
theorem short_hit {t : ℕ} (hv : a.N₀ ≤ vol X)
    (ht : (t : ℝ) * a.N₀ ≤ vol X / 4) (w : I → Bool) :
    3/4 * D.smallFraction t w ≤ (pinLaw X D.first a.N₀).E
      (fun R => min (D.smallFraction t w) (D.z R w)) := by
  let S := univ.filter fun x => (D.companions w x).card ≤ t
  let Z := fun R => slice D.first (D.openSet R w)
  let M := pinLaw X D.first a.N₀
  have a1 (x) (hx : x ∈ S) : (3:ℝ)/4 ≤ M.E fun R => ind (x ∈ Z R) := by
    have e := D.contact a.N_pos.le hv w x
    have l : ((D.companions w x).card : ℝ) * (a.N₀ / vol X) ≤ 1/4 := by
      rw [← mul_div_assoc,div_le_iff₀ (vol_pos X)]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_filter.mp hx).2) a.N_pos.le).trans ?_
      linarith only [ht]
    have b : M.E (fun R => ind (x ∈ Z R)) + M.prob (fun R => x ∉ Z R) = 1 := by
      rw [Law.prob, ← Law.add, ← M.const 1]
      apply M.congr
      intro R
      by_cases h : x ∈ Z R <;> simp [h]
    have c : M.prob (fun R => x ∉ Z R) ≤ 1/4 := e.trans l
    linarith only [b,c]
  have sumle := sum_le_sum a1
  rw [sum_const,nsmul_eq_mul,← Law.sum M S (fun x R => ind (x ∈ Z R))] at sumle
  have eq : 3/4 * D.smallFraction t w =
      ((S.card:ℝ) * (3/4)) * (vol X)⁻¹ := by
    change 3/4 * ((S.card:ℝ) / vol X) = _
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_right sumle (inv_nonneg.mpr (vol_pos X).le)).trans ?_
  rw [← Law.mul_const]
  apply M.mono
  intro R
  have e : ∑ x ∈ S, ind (x ∈ Z R) = ((S ∩ Z R).card:ℝ) := by
    rw [← sum_ind]
    rw [← sum_subset (f := fun x => ind (x ∈ S ∩ Z R)) (subset_univ S) (by
      intro x _ hx; simp [hx])]
    exact sum_congr rfl (fun x hx => by simp [hx])
  rw [e,← div_eq_mul_inv]
  exact le_min
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left)) (vol_pos X).le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) (vol_pos X).le)

theorem short_bad {t : ℕ} (hv : a.N₀ ≤ vol X)
    (ht : (t : ℝ) * a.N₀ ≤ vol X / 4) (w : I → Bool) :
    ind (2*a.δ < D.smallFraction t w) ≤
      4 * (pinLaw X D.first a.N₀).prob (fun R => ¬ D.Good a R w) := by
  let M := pinLaw X D.first a.N₀
  by_cases h : 2*a.δ < D.smallFraction t w
  case neg =>
    rw [ind_false h]
    exact mul_nonneg (by norm_num) (Law.prob_mem _ _).1
  rw [ind_true h]
  have e : M.E (fun R => min (D.smallFraction t w) (D.z R w)) ≤
      a.δ + M.prob (fun R => ¬ D.Good a R w) * D.smallFraction t w := by
    rw [Law.prob, ← Law.mul_const, ← M.const a.δ, ← Law.add]
    apply M.mono
    intro R
    by_cases hgood : D.Good a R w
    · have hz : D.z R w ≤ a.δ := (div_le_iff₀ (vol_pos X)).mpr hgood
      simp only [hgood,not_true_eq_false,ind_false,not_false_eq_true,zero_mul,add_zero]
      exact (min_le_right ..).trans hz
    rw [ind_true hgood,one_mul]
    exact (min_le_left ..).trans (le_add_of_nonneg_left a.pos.le)
  apply le_of_mul_le_mul_right _ (show 0 < D.smallFraction t w by linarith [a.pos])
  change 1 * _ ≤ 4 * M.prob _ * _
  linarith only [h, (D.short_hit a hv ht w).trans e]

theorem small_tail (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : D.OnePoint a sp)
    (hv : a.N₀ ≤ vol X) {t : ℕ} (ht : (t : ℝ) * a.N₀ ≤ vol X / 4) :
    D.clock.prob (fun w => 2*a.δ < D.smallFraction t w) ≤ 8 * (1 / 2 : ℝ) ^ a.m := by
  have z := D.clock.mono (D.short_bad a hv ht)
  simp_rw [Law.const_mul,Law.prob] at z
  rw [Law.swap] at z
  have e : D.clock.prob (fun w => 2*a.δ < D.smallFraction t w) ≤ 4 * D.q a a.N₀ := z
  linarith only [e, D.q_tail a sp size few one hv]

end Toth34.Deck
