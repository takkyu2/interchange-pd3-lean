module

public import PD3.Coarsening

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current
variable {S : Type} [DecidableEq S] [Fintype S]
  {π : Equiv.Perm S} {P Q U : Finset S} {x : S} (f : S → ℝ)

theorem Cycle.to_site (h : Cycle π U) {y : S} (a : x ∈ U) (b : y ∈ U) :
    Live π {y} x := by
  by_contra n
  exact disjoint_left.mp (dead_disjoint π {y}) (mem_singleton_self y)
    (h.le_of_mem (closed_dead _ _) a (mem_dead.mpr n) b)

theorem Cycle.from_site (h : Cycle π U) (a : x ∈ U) (y : S) :
    y ∈ U ↔ Live π {y} x := by
  refine ⟨h.to_site a,?_⟩
  rintro ⟨n,m⟩
  rw [← mem_singleton.mp m]
  exact iterate_mem (fun z _h => (h.1 z).mpr _h) ((h.1 x).mpr a) n

theorem Cycle.is_orbit (h : Cycle π U) (a : x ∈ U) :
    U = orbitIn univ π x := by
  ext y
  refine ⟨fun b => ?_,fun b => ?_⟩
  · obtain ⟨n,m⟩ := h.to_site a b
    exact mem_filter.mpr ⟨mem_univ _,n+1,mem_singleton.mp m⟩
  obtain ⟨n,rfl⟩ := (mem_filter.mp b).2
  exact iterate_mem (fun z _h => (h.1 z).mpr _h) a n

omit [DecidableEq S] in
theorem no_pins (π : Equiv.Perm S) : dead π ∅ = univ :=
  eq_univ_of_forall fun _ => mem_dead.mpr fun ⟨_,k⟩ => notMem_empty _ k

theorem all_loops (π : Equiv.Perm S) : internal π ∅ = cycles univ π := by
  ext U
  constructor
  · intro h
    have k := (internal_iff.mp h).2
    obtain ⟨x,hx⟩ := k.2.1
    exact mem_image.mpr ⟨x,mem_univ _,(k.is_orbit hx).symm⟩
  intro h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  obtain ⟨V,⟨v,m⟩,_⟩ := one_cycle (π := π) (P := ∅) (z := x) (by rw [no_pins]; exact mem_univ _)
  rwa [← (internal_iff.mp v).2.is_orbit m]

end Current

end PD3
