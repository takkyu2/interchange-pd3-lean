module

public import PD3.OuterGrid

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Canopy

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


/-- All admissible lifts of one point. The grid of potential bad blocks
must not depend on a choice of cut on the torus. -/
def lifts (x : X) := (cube (0 : Coord 3) N).filter fun z => C.proj z = x

def inspect (B R j : ℕ) (x : X) :=
  (lifts C x).biUnion fun z => cube (down (B^j) z) (R + 10000*B + 1)

omit [DecidableEq X] in
theorem same_down (n : 0 < N) {u v : Coord 3} (e : down N u = down N v) :
    Close (N-1) u v := by
  intro i
  have a : (0:ℤ) < N := by exact_mod_cast n
  have h := congrFun e i
  change u i / (N:ℤ) = v i / (N:ℤ) at h
  have k := Int.emod_add_mul_ediv (u i) N
  rw [h] at k
  rw [abs_le]
  have g := Int.emod_add_mul_ediv (v i) N
  have := Int.emod_lt_of_pos (u i) a
  have := Int.emod_lt_of_pos (v i) a
  have := Int.emod_nonneg (u i) a.ne'
  have := Int.emod_nonneg (v i) a.ne'
  omega

theorem lifts_bound (x : X) : (lifts C x).card ≤ 5^3 := by
  by_cases hn : 0 < N
  case neg =>
    refine (card_filter_le _ _).trans ?_
    rw [cube_card]
    exact Nat.pow_le_pow_left (by omega) _
  have f : Set.InjOn (down (d := 3) N) (↑(lifts C x) : Set (Coord 3)) := by
    intro u hu v hv e
    apply C.short (show N-1 < N by omega) (same_down hn e)
    exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  rw [← card_image_of_injOn f]
  have g : (lifts C x).image (down N) ⊆ cube (0 : Coord 3) 2 := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    apply in_cube.mpr
    apply compress hn
    rw [dil_zero]
    exact (in_cube.mp (mem_filter.mp hz).1).extend (Grid.round hn z) (by omega)
  exact (card_le_card g).trans_eq (cube_card _ _)

theorem inspect_root (B R j : ℕ) (x : X) : C.checkAt B R j x ⊆ inspect C B R j x :=
  fun _ hu => mem_biUnion.mpr ⟨C.root x,mem_filter.mpr ⟨in_cube.mpr (C.height x),C.repr x⟩,hu⟩

def shadow (B R j : ℕ) (x : X) (O : Finset X) :=
  ∃ u ∈ inspect C B R j x, ∃ T ∈ C.witnesses B j u, T ⊆ O

theorem shadow_of_atom {O : Finset X} {x : X} (a : atom C B R j x O) :
    shadow C B R j x O := by
  obtain ⟨u,w,t⟩ := a
  exact ⟨u,inspect_root C _ _ _ _ w,t⟩

theorem inspect_distance (b : 0 < B) (r : 0 < R) {u : Coord 3} {x : X}
    (e : u ∈ inspect C B R j x) :
    G.dist x (C.proj (loc B j u)) + 16*B^j ≤ width B R j := by
  obtain ⟨z,m,v⟩ := mem_biUnion.mp e
  have y := C.project ((Grid.round (pow_pos b j) z).tri
    ((in_cube.mp v).dilate (B^j)))
  rw [(mem_filter.mp m).2] at y
  have q := Nat.mul_le_mul_left (B^j) (base_width (B := B) r)
  unfold width loc
  linarith only [y,q,Nat.zero_le (B^j)]

end Canopy
end Gap

end PD3
