module

public import PD3.AtlasShift
public import PD3.SafeLeg
public import PD3.ScheduleGap
public import PD3.Simultaneous

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Canopy

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J i j k r R H L : ℕ} (C : Chart 3 N G)

/-- The outer tests need only one fixed depth of sparse simultaneous
pin estimates. Descend to that depth before enumerating witnesses. -/
theorem descend (b : 100000 ≤ B) (m : j ≤ i) {u : Coord 3} {U : Finset X}
    (d : Close H 0 (loc B i u)) (e : H + 16*B^i ≤ L) (t : U ∈ C.witnesses B i u) :
    ∃ v ∈ cube (0 : Coord 3) L, ∃ V ∈ C.witnesses B j v, V ⊆ U := by
  induction i, m using Nat.le_induction generalizing H u U with
  | base =>
    refine ⟨u,in_cube.mpr ?_,U,t,subset_rfl⟩
    have p : 0 < B^j := pow_pos (by omega) _
    apply compress p
    rw [dil_zero]
    exact d.mono ((show H ≤ L by omega).trans (Nat.le_mul_of_pos_left _ p))
  | succ i _ ih =>
    rw [Chart.witnesses] at t
    obtain ⟨⟨v,w⟩,g,h⟩ := mem_biUnion.mp t
    obtain ⟨⟨V,W⟩,p,rfl⟩ := mem_image.mp h
    have s := child_close (mem_product.mp (mem_filter.mp g).1).1 i
    have l : 2*B^i ≤ B^(i+1) := (Nat.mul_le_mul_right _ (show 2 ≤ B by omega)).trans_eq
      (pow_succ' _ _).symm
    obtain ⟨a,z,T,f,c⟩ := ih (d.tri s) (by omega) (mem_product.mp p).1
    exact ⟨a,z,T,f,c.trans subset_union_left⟩

def reachBound (B R N : ℕ) := N + N*(R+10000*B+1) + 17*N

theorem descend_shadow (g : RangeOK B N J) (m : j ≤ i) (e : i ≤ J)
    {x : X} {O : Finset X} (w : shadow C B R i x O) :
    ∃ v ∈ cube (0 : Coord 3) (reachBound B R N), ∃ V ∈ C.witnesses B j v, V ⊆ O := by
  obtain ⟨u,h,T,t,a⟩ := w
  obtain ⟨z,d,p⟩ := mem_biUnion.mp h
  have b : 0 < B := by linarith [g.base]
  have l := (in_cube.mp (mem_filter.mp d).1).tri (Grid.round (pow_pos b i) z)
  have y := l.tri ((in_cube.mp p).dilate (B^i))
  have c : B^i ≤ N := by have := g.atScale e; omega
  obtain ⟨v,r,V,k,F⟩ := descend C g.base m y
    (L := reachBound B R N) (by
      unfold reachBound
      have := Nat.mul_le_mul_right (R+10000*B+1) c
      omega) t
  exact ⟨v,r,V,k,F.trans a⟩

theorem certificate (g : RangeOK B N J) (m : j ≤ J) (p : 0 < R)
    {O : Finset X} (w : ¬Frequent G (width B R j) (width B R j) (blocked C B J R O)) :
    (∃ x, ∃ U ∈ catalog C B R j x, U ⊆ O) ∨
    (∃ v ∈ cube (0 : Coord 3) (reachBound B R N), ∃ V ∈ C.witnesses B j v, V ⊆ O) := by
  by_cases d : ∃ i ∈ Icc j J, ∃ x : X, shadow C B R i x O
  · obtain ⟨i,e,x,a⟩ := d
    exact .inr (descend_shadow C g (mem_Icc.mp e).1 (mem_Icc.mp e).2 a)
  unfold Frequent at w
  push Not at w
  obtain ⟨T,s,x,hx,k⟩ := w
  refine .inl ⟨x,saturated C g p s m le_rfl hx ((G.self _).trans_le (Nat.zero_le _)) ?_⟩
  intro y hy l
  obtain ⟨i,e,b⟩ := k y hy l
  exact ⟨i,le_of_not_ge (fun c => d ⟨i,mem_Icc.mpr ⟨c,e⟩,y,b⟩),b⟩

end Canopy
end Gap

end PD3
