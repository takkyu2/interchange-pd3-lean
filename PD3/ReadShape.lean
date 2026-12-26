module

public import PD3.ArcExposure

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S : Type*} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P U V : Finset S} {x y : S}


def readSet (π : Equiv.Perm S) (P Q : Finset S) (x : S) :=
  dead π P ∪ inputs π Q x

omit [Fintype S] in
theorem before_lag {k : ℕ} (hk : k < lag π P x) : π^[k] (π x) ∉ P :=
  fun h => not_le.mpr hk (lag_le h)

omit [Fintype S] in
theorem input_root (h : y ∈ inputs π P x) (b : y ∈ P) : y = x := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  have := mem_range.mp hk
  cases k with
  | zero => rfl
  | succ k => exact False.elim (before_lag (π := π) (x := x) (k := k) (by omega) b)

omit [Fintype S] in
theorem visited {k : ℕ} (h : k ≤ lag π P x) : Visit π P x (π^[k] x) := by
  induction k with
  | zero => exact .source
  | succ k ih =>
    rw [iterate_succ_apply']
    apply (ih (by omega)).advance
    rw [← iterate_succ_apply' π,iterate_succ_apply]
    exact before_lag h

omit [Fintype S] in
theorem tip_inj (hx : x ∈ P) (hy : y ∈ P) (e : tip π P x = tip π P y) :
    x = y := by
  rw [tip,tip,← iterate_succ_apply,← iterate_succ_apply,iterate_succ_apply',
    iterate_succ_apply'] at e
  have a := visited (π := π) (P := P) (x := x) le_rfl
  rw [π.injective e] at a
  exact a.unique hx hy (visited le_rfl)

theorem read_pin (e : P ⊆ U) (h : y ∈ readSet π P U x) (b : y ∈ P) : y = x := by
  rcases mem_union.mp h with a|a
  · exact False.elim (disjoint_left.mp (dead_disjoint π P) b a)
  exact input_root a (e b)

theorem read_step (h : y ∈ readSet π P U x) :
    π y ∈ readSet π P U x ∨ π y = tip π U x := by
  rcases mem_union.mp h with a|a
  · exact Or.inl (mem_union_left _ ((dead_closed ..).mpr a))
  obtain ⟨k,hk,rfl⟩ := mem_image.mp a
  have := mem_range.mp hk
  rcases lt_or_eq_of_le (show k ≤ lag π U x by omega) with b|b
  · exact Or.inl (mem_union_right _ (mem_image.mpr ⟨k+1,mem_range.mpr (by omega),
      iterate_succ_apply' ..⟩))
  rw [b,← iterate_succ_apply' π,iterate_succ_apply]
  exact Or.inr rfl

theorem read_prev (h : π y ∈ readSet π P U x) (b : π y ≠ x) : y ∈ readSet π P U x := by
  rcases mem_union.mp h with a|a
  · exact mem_union_left _ ((dead_closed ..).mp a)
  obtain ⟨k,hk,g⟩ := mem_image.mp a
  have := mem_range.mp hk
  cases k with
  | zero => exact (b g.symm).elim
  | succ k =>
    rw [iterate_succ_apply'] at g
    exact mem_union_right _ (mem_image.mpr ⟨k,mem_range.mpr (by omega),π.injective g⟩)

/-- All paths cut from the read set, except possibly one, meet the test
again before a random pin. The exceptional exit is the tip itself. -/
theorem test_success {T R : Finset S} (e : P ⊆ U) (r : R ⊆ P)
    (n : x ∉ R) (q : y ∈ readSet π P U x) (b : y ∈ T)
    (d : ∀ v ∈ inputs π (T ∪ R) y, π v ≠ tip π U x) :
    Route.exit π (T ∪ R) y ∈ (T \ R).image some := by
  have l : Live π (T ∪ R) y := pin_live π (mem_union_left _ b)
  rw [exit_tip l]
  have f (j : ℕ) (hj : j ≤ lag π (T ∪ R) y+1) : π^[j] y ∈ readSet π P U x := by
    induction j with
    | zero => exact q
    | succ j ih =>
      rw [iterate_succ_apply']
      exact (read_step (ih (by omega))).resolve_right
        (d _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))
  have u : tip π (T ∪ R) y ∈ readSet π P U x := f _ le_rfl
  have o : tip π (T ∪ R) y ∉ R := fun h => n ((read_pin e u (r h)) ▸ h)
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨(mem_union.mp l.mem).resolve_right o,o⟩)

omit [Fintype S] in
theorem input_unique (hx : x ∈ P) (hy : y ∈ P) {z : S}
    (a : z ∈ inputs π P x) (b : z ∈ inputs π P y) : x = y := by
  have r {w t : S} (h : t ∈ inputs π P w) : Visit π P w t := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact visited (Nat.le_of_lt_succ (mem_range.mp hi))
  exact (r a).unique hx hy (r b)

end Current

end PD3
