module

public import PD3.LoopOrbit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (w : I → Bool)
  {U P : Finset X} {x : X}

theorem lift_loop (h : U ∈ internal (turn C w) P) :
    ∃ Z ∈ internal (C.circuit.perm w) (face C.circuit.first P), slice C.circuit.first Z = U := by
  obtain ⟨a,b⟩ := internal_iff.mp h
  obtain ⟨x,hx⟩ := b.2.1
  have z : (C.circuit.first,x) ∈ dead (C.circuit.perm w) (face C.circuit.first P) := by
    rw [← in_slice,slice_dead]
    exact a hx
  obtain ⟨Z,⟨v,m⟩,_⟩ := one_cycle z
  refine ⟨Z,v,?_⟩
  ext y
  rw [in_slice,(internal_iff.mp v).2.from_site m,b.from_site hx,
    ← live_slice C w {y} x]
  simp [face]

theorem project_loops (P : Finset X) (F : I × X → ℝ) (f : X → ℝ)
    (e : ∀ Z, Closed (C.circuit.perm w) Z → ∑ z ∈ Z, F z = ∑ x ∈ slice C.circuit.first Z, f x) :
    cycleSquares (turn C w) P f ≤
      cycleSquares (C.circuit.perm w) (face C.circuit.first P) F := by
  choose! Z v r using fun U (h : U ∈ internal (turn C w) P) => lift_loop C w h
  refine sum_le_sum_of_injOn Z ?_ (image_subset_iff.mpr v) ?_ (fun _ _ _ => sq_nonneg _)
  · intro U h V k m
    exact (r _ h).symm.trans ((congrArg (slice C.circuit.first) m).trans (r _ k))
  intro U h
  rw [e _ (internal_iff.mp (v _ h)).2.1,r _ h]

end Current

end PD3
