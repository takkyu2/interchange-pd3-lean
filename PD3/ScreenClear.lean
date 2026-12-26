module

public import PD3.ReadEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {π τ : Equiv.Perm S} {P U A : Finset S} {x y : S}

theorem dead_screen (d : A ⊆ P) :
    Disjoint (A.biUnion (inputs π P)) (dead π P) := by
  refine disjoint_left.mpr fun z u v => ?_
  obtain ⟨x,h,b⟩ := mem_biUnion.mp u
  obtain ⟨i,_,rfl⟩ := mem_image.mp b
  apply mem_dead.mp v
  have b₀ (k : ℕ) : Live π P (π^[k] x) := by
    induction k with
    | zero => exact pin_live _ (d h)
    | succ k ih => rw [iterate_succ_apply',live_iff]; exact ih
  exact b₀ i

theorem screen_clear (d : A ⊆ P) (a : ∀ z ∈ screen π P A, π z = τ z) :
    Clear τ (P ∪ screen π P A) ↔ dead τ P = dead π P := by
  have s : Published τ P (dead π P) :=
    ⟨(closed_eq (fun z hz => a z (mem_union_left _ hz))).mp (closed_dead _ _),dead_disjoint ..⟩
  have e : A.biUnion (inputs π P) = A.biUnion (inputs τ P) :=
    biUnion_congr rfl fun x hx => (inputs_eq (pin_live π (d hx))
      (fun z hz => a z (screen_inputs hx hz))).2.2.symm
  constructor
  · intro c
    have k : Closed τ (dead τ P \ dead π P) := (closed_dead τ P).sdiff s.1
    have u : Disjoint (P ∪ screen π P A) (dead τ P \ dead π P) := by
      rw [screen,e,disjoint_union_left,disjoint_union_left]
      exact ⟨disjoint_of_subset_right sdiff_subset (dead_disjoint ..),
        disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a),
        disjoint_of_subset_right sdiff_subset (dead_screen d)⟩
    have q := k.sub_dead u
    rw [clear_iff.mp c,subset_empty,sdiff_eq_empty_iff_subset] at q
    exact Subset.antisymm q (s.1.sub_dead s.2)
  intro h x
  have l := (all_iff s).mpr h.symm x
  exact ⟨_,union_subset_union (Subset.refl _) subset_union_left l.mem⟩

end Current

end PD3
