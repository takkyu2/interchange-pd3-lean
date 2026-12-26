module

public import PD3.Shift

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open MeasureTheory
namespace Separation

theorem avoid (c : ℝ) : ∀ᵐ t : unitInterval, (t:ℝ) ≠ c := by
  by_cases h : c ∈ Set.Icc (0:ℝ) 1
  · exact (Measure.ae_ne volume (⟨c,h⟩ : unitInterval)).mono fun _ p a => p (Subtype.ext a)
  exact ae_of_all _ fun t e => h (e ▸ t.property)

theorem head_range : ∀ᵐ u ∂sticks, 0 < (u 0:ℝ) ∧ (u 0:ℝ) < 1 := by
  have a : ∀ᵐ t : unitInterval, 0 < (t:ℝ) ∧ (t:ℝ) < 1 :=
    ((avoid 0).and (avoid 1)).mono fun t p =>
      ⟨lt_of_le_of_ne t.property.1 (Ne.symm p.1),lt_of_le_of_ne t.property.2 p.2⟩
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure unitInterval)) 0] at a
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable a

theorem piece_pos (i : ℕ) : ∀ᵐ u ∂sticks, 0 < piece u i := by
  induction i with
  | zero => exact head_range.mono (fun u h => by rw [piece_first]; exact h.1)
  | succ i ih =>
    rw [← rest_map] at ih
    filter_upwards [head_range,ae_of_ae_map measurable_rest.aemeasurable ih] with u a b
    rw [piece_rest]
    exact mul_pos (sub_pos.mpr a.2) b

theorem head_distinct (i : ℕ) : ∀ᵐ u ∂sticks, piece u 0 ≠ piece u (i+1) := by
  let F (z : unitInterval × Sticks) := (z.1:ℝ) ≠ (1-(z.1:ℝ))*piece z.2 i
  have e : ∀ᵐ z ∂(volume : Measure unitInterval).prod sticks, F z := by
    rw [← Measure.prod_swap]
    have m : MeasurableSet {z | F z} :=
      (measurableSet_eq_fun (measurable_subtype_coe.comp measurable_fst)
        ((measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).mul
          ((measurable_piece i).comp measurable_snd))).compl
    rw [ae_map_iff measurable_swap.aemeasurable m]
    apply (Measure.ae_prod_iff_ae_ae (p := fun z => F z.swap) (measurable_swap m)).mpr
    · refine ae_of_all _ fun u => (avoid (piece u i / (1 + piece u i))).mono fun t h d => ?_
      have p : 0 < 1 + piece u i := by linarith [piece_nonneg u i]
      apply h
      rw [eq_div_iff p.ne']
      change (t:ℝ) = (1-t.val)*piece u i at d
      linarith only [d]
  rw [← split_sticks] at e
  filter_upwards [ae_of_ae_map ((measurable_pi_apply 0).prodMk measurable_rest).aemeasurable e]
    with u h
  rw [piece_first,piece_rest]
  exact h


theorem pair_ae {i j : ℕ} (h : i < j) : ∀ᵐ u ∂sticks, piece u i ≠ piece u j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact head_distinct j
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have q := ih (j := j) (by omega)
      rw [← rest_map] at q
      filter_upwards [head_range,ae_of_ae_map measurable_rest.aemeasurable q] with u a b
      rw [piece_rest,piece_rest]
      exact (mul_right_injective₀ (sub_pos.mpr a.2).ne').ne b

theorem piece_inj : ∀ᵐ u ∂sticks, Injective (piece u) := by
  have a : ∀ i j : ℕ, ∀ᵐ u ∂sticks, i ≠ j → piece u i ≠ piece u j := by
    intro i j
    rcases lt_trichotomy i j with h|h|h
    · exact (pair_ae h).mono fun _ a _ => a
    · exact ae_of_all _ fun _ e => (e h).elim
    exact (pair_ae h).mono fun _ a _ => Ne.symm a
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (a i))] with u p
  exact fun i j h => by_contra fun d => p i j d h

theorem exists_at {w : ℕ → ℝ} (a : Summable w) (b : ∀ j, 0 < w j) (i : ℕ) :
    ∃ j, atRank w i j := by
  choose r h using fun j => rank_exists a (b j)
  by_contra e
  have c (j : ℕ) : r j < i := by
    by_contra! d
    have z := descending_anti w d
    rw [(h j).value,descending_absent e] at z
    exact (b j).not_ge z
  let f : ℕ → Fin i := fun j => ⟨r j,c j⟩
  have y : Injective f := by
    intro j l t
    have u : r j = r l := congrArg Fin.val t
    exact (h j).unique (by rw [u]; exact h l)
  have : Finite ℕ := Finite.of_injective f y
  exact not_finite ℕ

theorem strict_law : ∀ᵐ u ∂sticks, (∀ i, 0 < pd u i) ∧ StrictAnti (pd u) := by
  filter_upwards [ae_all_iff.mpr piece_pos,piece_inj] with u a b
  have h := exists_at (stick_summable u) a
  constructor
  · intro i
    obtain ⟨j,c⟩ := h i
    rw [pd,c.value]
    exact a _
  intro i j e
  obtain ⟨k,c⟩ := h i
  obtain ⟨l,d⟩ := h j
  refine lt_of_le_of_ne (pd_anti u e.le) ?_
  rw [pd,d.value,c.value]
  intro t
  exact e.ne (c.single (by rw [← b t]; exact d))


end Separation

end PD3
