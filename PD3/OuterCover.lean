module

public import PD3.OuterTree

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Canopy

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


theorem saturated (g : RangeOK B N J) (rr : 0 < R) {T O : Finset X}
    (s : Spans G r T) (hj : j ≤ J) (k : width B R j ≤ r) {a x : X}
    (hx : x ∈ T) (d : G.dist a x ≤ width B R j)
    (bad : ∀ y ∈ T, G.dist x y ≤ width B R j → ∃ i ≤ j, shadow C B R i y O) :
    ∃ U ∈ catalog C B R j a, U ⊆ O := by
  induction j generalizing a x with
  | zero =>
    obtain ⟨i,hi,l⟩ := bad x hx ((G.self x).trans_le (Nat.zero_le _))
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact shadow_catalog C g hj rr (by omega) l
  | succ j ih =>
    by_cases p : ∃ y ∈ T, G.dist x y ≤ width B R (j+1) ∧ shadow C B R (j+1) y O
    · obtain ⟨y,_,dy,h⟩ := p
      exact shadow_catalog C g hj rr ((C.triangle d dy).trans (by omega)) h
    have w := grow_width g.base R j
    have f (y) (hy : y ∈ T) (e : G.dist x y ≤ 30*width B R j) (u)
        (m : G.dist u y ≤ width B R j) :
        ∃ U ∈ catalog C B R j u, U ⊆ O := by
      refine ih (by omega) (by omega) hy m ?_
      intro z hz v
      have l : G.dist x z ≤ width B R (j+1) := (C.triangle e v).trans (by omega)
      obtain ⟨i,hi,r⟩ := bad z hz l
      have n : i ≠ j+1 := fun b => p ⟨z,hz,l,b ▸ r⟩
      exact ⟨i,by omega,r⟩
    obtain ⟨y,hy,v⟩ := s x hx (30*width B R j) (by omega)
    exact combine_catalog C g.base rr (by omega) ((C.triangle d v.le).trans (by omega)) v
      (f x hx ((G.self _).trans_le (Nat.zero_le _))) (f y hy v.le)

theorem cover_failure (g : RangeOK B N J) (rr : 0 < R) (hj : j ≤ J)
    (k : width B R j ≤ r) {O : Finset X} {bad : X → Prop}
    (h : ∀ x, bad x → ∃ i ≤ J, shadow C B R i x O)
    (f : ¬ Frequent G r (width B R j) bad) :
    ∃ i ∈ Icc j J, ∃ x : X, ∃ U ∈ catalog C B R i x, U ⊆ O := by
  by_cases e : ∃ i ∈ Icc j J, ∃ x : X, shadow C B R i x O
  · obtain ⟨i,hi,x,u⟩ := e
    refine ⟨i,hi,x,shadow_catalog C g (mem_Icc.mp hi).2 rr ?_ u⟩
    rw [G.self]
    exact Nat.zero_le _
  unfold Frequent at f
  push Not at f
  obtain ⟨T,s,x,hx,p⟩ := f
  refine ⟨j,mem_Icc.mpr ⟨le_rfl,hj⟩,x,saturated C g rr s hj k hx
    ((G.self x).trans_le (Nat.zero_le _)) ?_⟩
  intro y hy dy
  obtain ⟨i,hi,v⟩ := h y (p y hy dy)
  exact ⟨i,le_of_not_ge (fun t => e ⟨i,mem_Icc.mpr ⟨t,hi⟩,y,v⟩),v⟩

end Canopy
end Gap

end PD3
