module

public import PD3.PowerJoinVector

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S : Type} [DecidableEq S] [Fintype S] {π : Equiv.Perm S}
  {P Q U : Finset S} {x y : S}

omit [Fintype S] in
theorem only_root (k : y ∈ Q.erase x) (h : x ∉ inputs π (Q.erase x) y) :
    inputs π (Q.erase x) y ∩ Q = {y} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr
    ⟨mem_inputs,(mem_erase.mp k).2⟩))
  intro z hz
  obtain ⟨a,b⟩ := mem_inter.mp hz
  have v : z ≠ x := fun g => h (g ▸ a)
  exact mem_singleton.mpr (input_root a (mem_erase.mpr ⟨v,b⟩))

omit [Fintype S] in
theorem two_roots (b : x ∈ Q) (k : y ∈ Q.erase x) (h : x ∈ inputs π (Q.erase x) y) :
    inputs π (Q.erase x) y ∩ Q = {x,y} := by
  refine Subset.antisymm ?_ (insert_subset (mem_inter.mpr ⟨h,b⟩) (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨mem_inputs,(mem_erase.mp k).2⟩)))
  intro z hz
  obtain ⟨u,w⟩ := mem_inter.mp hz
  by_cases l : z = x
  · exact mem_insert.mpr (.inl l)
  exact mem_insert_of_mem (mem_singleton.mpr (input_root u (mem_erase.mpr ⟨l,w⟩)))

theorem meet_tip (b : x ∈ Q) (k : y ∈ Q.erase x) (h : x ∈ inputs π (Q.erase x) y) :
    tip π Q y = x := by
  obtain ⟨j,u,e⟩ := mem_image.mp h
  have r := mem_range.mp u
  cases j with
  | zero => exact ((mem_erase.mp k).1 e).elim
  | succ j =>
    have a : lag π Q y ≤ j := lag_le (π := π) (P := Q) (x := y)
      (by rw [← iterate_succ_apply,e]; exact b)
    have d := (pin_live π (mem_erase.mp k).2).mem
    by_contra f
    exact before_lag (π := π) (P := Q.erase x) (x := y)
      (k := lag π Q y) (by omega) (mem_erase.mpr ⟨f,d⟩)

theorem tail_join (π : Equiv.Perm S) (d : P ⊆ Q) (k : y ∈ P) (f : S → ℝ) :
    tailFlow π P f y = ∑ z ∈ inputs π P y ∩ Q, tailFlow π Q f z := by
  have g := compress_tail f d (pin_live π k)
  rw [show shiftAt π Q f y = 0 from ite_eq_left (d k),sub_zero] at g
  rw [← g,Parts.flow π k]
  simp only [retained,← sum_filter,filter_mem_eq_inter]

end Current.Moment

end PD3
