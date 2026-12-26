module

public import PD3.SelectedCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (good : (G → Bool) → Prop)

variable {c p P good} {π τ : Equiv.Perm S} {x y : S} {C : Finset S}

/-- Flipping one output in a particular internal cycle and one on
a live strand removes exactly this cycle from the unmarked set. -/
theorem merge_live (a : Flip π τ x y) (h : C ∈ internal π P)
    (u : x ∈ C) (b : y ∉ dead π P) : dead τ P = dead π P \ C := by
  obtain ⟨s,t⟩ := internal_iff.mp h
  have n : ¬ (x ∈ dead π P ↔ y ∈ dead π P) := fun q => b (q.mp (s u))
  have e := crossing a (closed_dead π P) (closed_dead τ P) n
  have r := transfer_closed a.symm (closed_dead τ P) e
  have i := r.sub_dead (dead_disjoint τ P)
  refine Subset.antisymm (fun z hz => mem_sdiff.mpr ⟨i hz,?_⟩) ?_
  · intro j
    exact b (i (e.mp (t.le_of_mem r j hz u)))
  have q : x ∈ dead π P \ C ↔ y ∈ dead π P \ C := by simp [u,b]
  exact (transfer_closed a ((closed_dead π P).sdiff t.1) q).sub_dead
    (disjoint_of_subset_right sdiff_subset (dead_disjoint π P))

variable {w : G → Bool} {i : G} {d : Bool} {U : Finset S}

omit [Fintype S] [DecidableEq S] [Fintype G] in
theorem unchanged_exposure (a : Flip (c.perm w) (c.perm (update w i d)) x y)
    (n : x ≠ y) (b : x ∉ U) (l : y ∉ U) :
    freeze c (exposed c U) (update w i d) = freeze c (exposed c U) w := by
  have r : c.query x = some i := by
    by_contra e
    exact n ((c.perm w).injective ((c.local_change w i d x e).symm.trans a.left))
  have s : c.query y = some i := by
    by_contra e
    exact n ((c.perm w).injective (a.right.symm.trans (c.local_change w i d y e)))
  have k : i ∉ exposed c U := by
    intro j
    obtain ⟨z,hz,h⟩ := (exposed_iff c U i).mp j
    rcases c.capacity i x y z r s h n with rfl | rfl
    · exact b hz
    · exact l hz
  have e : blend (exposed c U) w (update w i d) = update w i d := by
    funext j
    by_cases g : j = i
    · simp [g,blend,k]
    simp [blend,update_of_ne g]
  exact e ▸ freeze_agree c (exposed c U) w (update w i d)

theorem return_cycle (a : Flip (c.perm w) (c.perm (update w i d)) x y)
    (h : C ∈ internal (c.perm w) P) (u : x ∈ C) (b : y ∉ dead (c.perm w) P)
    (pos : 0 < (joint p).mass (update w i d)) (k : good (update w i d)) :
    Accept c p P good (dead (c.perm w) P \ C) w := by
  have n : x ≠ y := fun e => b (e ▸ (internal_iff.mp h).1 u)
  exact ⟨_,pos,k,merge_live a h u b,unchanged_exposure a n (by simp [u]) (by simp [b])⟩

end Current

end PD3
