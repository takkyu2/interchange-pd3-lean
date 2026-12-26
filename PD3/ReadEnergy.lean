module

public import PD3.ReadShape
public import PD3.SelectedCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {π τ : Equiv.Perm S} {P U A : Finset S} {x y : S}

/-- The rows fixed by all closed unmarked cycles and a specified set
of arcs, indexed by their starting pins. -/
def screen (π : Equiv.Perm S) (P A : Finset S) :=
  dead π P ∪ A.biUnion (inputs π P)

theorem screen_root (d : A ⊆ P) : P ∩ screen π P A = A := by
  ext x
  rw [mem_inter,screen,mem_union,mem_biUnion]
  constructor
  · rintro ⟨h,z|⟨y,b,c⟩⟩
    · exact (disjoint_left.mp (dead_disjoint ..) h z).elim
    exact (input_root c h).symm ▸ b
  exact fun h => ⟨d h,.inr ⟨x,h,mem_inputs⟩⟩

theorem screen_inputs (h : x ∈ A) : inputs π P x ⊆ screen π P A :=
  fun _ e => mem_union_right _ (mem_biUnion.mpr ⟨_,h,e⟩)

theorem screen_prev (h : π x ∈ screen π P A) (u : π x ∉ P) (d : A ⊆ P) :
    x ∈ screen π P A := by
  rcases mem_union.mp h with a|a
  · exact mem_union_left _ ((dead_closed ..).mp a)
  obtain ⟨y,l,b⟩ := mem_biUnion.mp a
  have t := read_prev (P := P) (U := P) (π := π) (x := y) (y := x)
    (mem_union_right _ b) fun e => u (e.symm ▸ d l)
  exact (union_subset_union (Subset.refl _) (subset_biUnion_of_mem (inputs π P) l)) t

theorem screen_next (d : A ⊆ P) (h : x ∈ screen π P A) : π x ∈ P ∪ screen π P A := by
  rcases mem_union.mp h with a|a
  · exact mem_union_right _ (mem_union_left _ ((dead_closed ..).mpr a))
  obtain ⟨y,l,b⟩ := mem_biUnion.mp a
  rcases read_step (P := P) (U := P) (π := π) (x := y) (y := x)
      (mem_union_right _ b) with z|z
  · exact mem_union_right _ ((union_subset_union (Subset.refl _)
      (subset_biUnion_of_mem (inputs π P) l)) z)
  exact mem_union_left _ (z.symm ▸ tip_pin (pin_live π (d l)))

theorem screen_next_iff (d : A ⊆ P) (u : π x ∉ P) :
    π x ∈ screen π P A ↔ x ∈ screen π P A :=
  ⟨fun h => screen_prev h u d,fun h => (mem_union.mp (screen_next d h)).resolve_left u⟩

end Current

end PD3
