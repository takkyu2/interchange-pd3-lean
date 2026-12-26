module

public import PD3.ConcreteCost
public import PD3.MarkedCover
public import PD3.ReturnCycle

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


open Alarm
variable (C : Chart 3 N G) {q : ℝ} {s : X → X}

/-- The six lifts of the nearest neighbours of a lattice point. -/
def six (u : Coord 3) (a : Fin 3 × Bool) :=
  bump u a.1 (if a.2 then 1 else -1)

theorem six_mem (u : Coord 3) (a : Fin 3 × Bool) : six u a ∈ cube u 16 := by
  apply in_cube.mpr
  exact close_bump _ _ (by split <;> norm_num)

theorem six_injective (u : Coord 3) : Injective (six u) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have e := congrFun h i
  simp only [six,bump_same] at e
  by_cases a : i = j
  · subst j
    cases b <;> cases c <;> simp at e ⊢
  rw [bump_ne u a] at e
  split at e <;> omega

omit [DecidableEq X] in
theorem six_edge (u : Coord 3) (a : Fin 3 × Bool) :
    ∃ e ∈ G.edges, (e.x = C.proj u ∧ e.y = C.proj (six u a)) ∨
      (e.y = C.proj u ∧ e.x = C.proj (six u a)) := by
  obtain ⟨i,b⟩ := a
  cases b
  · obtain ⟨e,d,j,k⟩ := C.edge (bump u i (-1)) i
    exact ⟨e,d,.inr ⟨by simpa [bump_bump] using k,j⟩⟩
  obtain ⟨e,d,j,k⟩ := C.edge u i
  exact ⟨e,d,.inl ⟨j,k⟩⟩

theorem free_neighbour (g : RangeOK B N J) {O : Finset X} {x y : X}
    (a : ¬blocked C B J R O x) (d : G.dist x y ≤ R) :
    ∃ z ∉ O, ∃ e ∈ G.edges, (e.x = y ∧ e.y = z) ∨ (e.y = y ∧ e.x = z) := by
  obtain ⟨u,rfl,b⟩ := C.near d
  have hl := g.atScale (Nat.zero_le _)
  rw [pow_zero,mul_one] at hl
  have h : Injective (C.proj ∘ six u) := fun v w e =>
    six_injective u (cube_inj C (by omega) (six_mem u v) (six_mem u w) e)
  have m : ∃ i, C.proj (six u i) ∉ O := by
    by_contra! f
    refine a (blocked_of_atom C rfl (Nat.zero_le J)
      ⟨u,?_,univ.image (C.proj ∘ six u),mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩)
    · simp only [Chart.checkAt,pow_zero,down_one,in_cube]
      exact b.mono (by omega)
    · intro z hz
      obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨_,six_mem u v,rfl⟩
    · rw [card_image_of_injective _ h,card_univ]
      decide
    intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    exact f v
  obtain ⟨i,k⟩ := m
  exact ⟨_,k,six_edge C u i⟩

end Probe
end Gap

end PD3
