module

public import PD3.SurveyCost
public import PD3.CloudDepth

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Current

variable {S : Type*} [DecidableEq S] [Fintype S] {π : Equiv.Perm S}
  {P A T R : Finset S} {x y : S}

/-- Boundary crossings out of a revealed input have a specified tip,
even when a marked path ends back at its own starting pin. -/
theorem screen_exit (e : y ∈ screen π P A) (h : π y ∈ P) :
    ∃ x ∈ A, π y = tip π P x := by
  rcases mem_union.mp e with k|k
  · exact (disjoint_left.mp (dead_disjoint ..) h ((dead_closed ..).mpr k)).elim
  obtain ⟨x,b,j⟩ := mem_biUnion.mp k
  obtain ⟨i,m,rfl⟩ := mem_image.mp j
  have d := mem_range.mp m
  rw [← iterate_succ_apply' π,iterate_succ_apply] at h ⊢
  have u := lag_le h
  rw [show i = lag π P x by omega]
  exact ⟨x,b,rfl⟩

/-- A sparse test fails only on a segment containing a terminal input
of some specified arc. No restriction on the intersection of the
specified starting pins with the auxiliary random pins. -/
theorem screen_pass (a : A ⊆ P) (r : R ⊆ P) (q : y ∈ screen π P A) (b : y ∈ T)
    (d : ¬∃ x ∈ A, π.symm (tip π P x) ∈ inputs π (T ∪ R) y) :
    Route.exit π (T ∪ R) y ∈ (T \ R).image some := by
  have l : Live π (T ∪ R) y := pin_live π (mem_union_left _ b)
  rw [exit_tip l]
  have c (z) (k : z ∈ inputs π (T ∪ R) y) (m : z ∈ screen π P A) : π z ∉ P := by
    intro h
    obtain ⟨x,w,e⟩ := screen_exit m h
    exact d ⟨x,w,by rwa [← e,π.symm_apply_apply]⟩
  have g (i) (h : i ≤ lag π (T ∪ R) y) : π^[i] y ∈ screen π P A := by
    induction i with
    | zero => exact q
    | succ i ih =>
      have z := ih (by omega)
      rw [iterate_succ_apply']
      exact (screen_next_iff a (c _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩) z)).mpr z
  have o : tip π (T ∪ R) y ∉ R := by
    intro h
    rw [tip,← iterate_succ_apply,iterate_succ_apply'] at h
    exact c _ (mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_self _),rfl⟩)
      (g _ le_rfl) (r h)
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨(mem_union.mp l.mem).resolve_right o,o⟩)

end Current

end PD3
