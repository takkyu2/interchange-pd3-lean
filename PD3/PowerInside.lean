module

public import PD3.PowerSigned

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S : Type} [DecidableEq S] [Fintype S] {π σ : Equiv.Perm S}
  {U P C D : Finset S}

def inside (π : Equiv.Perm S) (U : Finset S) := U.powerset.filter (Cycle π)

omit [Fintype S] [DecidableEq S] in
theorem cycle_iff (a : ∀ z ∈ C, π z = σ z) : Cycle π C ↔ Cycle σ C := by
  unfold Cycle
  refine and_congr (closed_eq a) (and_congr Iff.rfl ?_)
  apply forall_congr'
  intro V
  apply forall_congr'
  intro v
  rw [closed_eq (fun z h => a z (v h) : ∀ z ∈ V, π z = σ z)]

omit [Fintype S] [DecidableEq S] in
theorem inside_eq (a : ∀ z ∈ U, π z = σ z) : inside π U = inside σ U := by
  ext C
  simp only [inside,mem_filter,mem_powerset]
  exact and_congr_right fun h => cycle_iff fun z k => a z (h k)

omit [DecidableEq S] in
theorem distinct {C D : Finset S} (h : C ∈ internal π P) (k : D ∈ internal π P)
    (n : D ≠ C) : Disjoint D C := by
  refine disjoint_left.mpr fun z u v => ?_
  obtain ⟨_,_,w⟩ := one_cycle (P := P) ((internal_iff.mp h).1 v)
  exact n ((w D ⟨k,u⟩).trans (w C ⟨h,v⟩).symm)

theorem inside_removed (h : C ∈ internal π P) :
    inside π (dead π P \ C) = (internal π P).erase C := by
  ext D
  rw [inside,mem_filter,mem_powerset,mem_erase]
  constructor
  · rintro ⟨u,k⟩
    refine ⟨?_,internal_iff.mpr ⟨u.trans sdiff_subset,k⟩⟩
    rintro rfl
    obtain ⟨x,hx⟩ := k.2.1
    exact (mem_sdiff.mp (u hx)).2 hx
  rintro ⟨n,v⟩
  obtain ⟨d,m⟩ := internal_iff.mp v
  exact ⟨fun _ k => mem_sdiff.mpr ⟨d k,disjoint_left.mp (distinct h v n) k⟩,m⟩

end Current.Moment

end PD3
