module

public import PD3.Spanning

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Canopy

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


def factor (B : ℕ) := 20000*B + 100
def width (B R j : ℕ) := factor B * R * B^j

theorem base_width (r : 0 < R) : R + 10000*B + 32 ≤ factor B * R := by
  unfold factor
  have := Nat.le_mul_of_pos_right B r
  nlinarith only [this,r]

theorem width_pos (b : 0 < B) (r : 0 < R) (j : ℕ) : 0 < width B R j :=
  Nat.mul_pos (lt_of_lt_of_le (by omega) (base_width r)) (pow_pos b j)

theorem pow_le_width (r : 0 < R) (j : ℕ) : B^j ≤ width B R j :=
  Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by omega) (base_width r))

theorem width_succ (B R j : ℕ) :
    width B R (j+1) = width B R j * B := by unfold width; ring

theorem grow_width (b : 100000 ≤ B) (R j : ℕ) :
    100000 * width B R j ≤ width B R (j+1) := by
  rw [width_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ b

theorem width_mono (b : 0 < B) (R : ℕ) (h : j ≤ k) : width B R j ≤ width B R k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right b h)

/-- A local net at the next finer scale. Representatives need no
compatibility across the torus seam. -/
def neighbors (B R j : ℕ) (a : X) :=
  (cube (down (width B R j) (C.root a)) (2*B+2)).image
    (fun v => C.proj (dil (width B R j) v))

def netSize (B : ℕ) := (4*B+5)^3

theorem neighbor_count (B R j : ℕ) (a : X) :
    (neighbors C B R j a).card ≤ netSize B := by
  refine card_image_le.trans ?_
  rw [cube_card,netSize,show 2*(2*B+2)+1 = 4*B+5 by omega]

theorem near_neighbor (b : 0 < B) (r : 0 < R) {a x : X}
    (h : G.dist a x ≤ 2*width B R (j+1)) :
    ∃ y ∈ neighbors C B R j a, G.dist y x ≤ width B R j := by
  let m := width B R j
  have mp : 0 < m := width_pos b r _
  obtain ⟨u,rfl,e⟩ := C.near h
  have l := Grid.round mp (C.root a)
  have f := Grid.round mp u
  refine ⟨_,mem_image.mpr ⟨down m u,in_cube.mpr ?_,rfl⟩,C.project f.symm⟩
  apply compress mp
  apply (l.symm.tri e).extend f
  rw [width_succ]
  change m + 2*(m*B) + m ≤ m*(2*B+2)
  exact le_of_eq (by ring)

def Shape (G : Ground X) (B R j : ℕ) (a : X) (T : Finset X) :=
  T.card = 6*2^j ∧ Sparse G B 2 T ∧ T ⊆ ball G a (4*width B R j)

def atom (B R j : ℕ) (x : X) (O : Finset X) :=
  ∃ u ∈ C.checkAt B R j x, ∃ T ∈ C.witnesses B j u, T ⊆ O

theorem obstacle_atom {O : Finset X} {x : X} (h : C.irregular B J R O x) :
    ∃ k ≤ J, atom C B R k x O := by
  obtain ⟨k,hk,u,hu,e⟩ := h
  unfold Chart.Clear at e
  push Not at e
  exact ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),u,hu,e⟩

theorem atom_mono {x : X} {O W : Finset X} (h : atom C B R k x O) (e : O ⊆ W) :
    atom C B R k x W := by
  obtain ⟨u,i,T,t,v⟩ := h
  exact ⟨u,i,T,t,v.trans e⟩

omit [DecidableEq X] in
theorem check_distance (b : 0 < B) (r : 0 < R) {u : Coord 3} {x : X}
    (e : u ∈ C.checkAt B R j x) :
    G.dist x (C.proj (loc B j u)) + 16*B^j ≤ width B R j := by
  have y := C.project (((Grid.round (pow_pos b j) (C.root x))).tri
    ((in_cube.mp e).dilate (B^j)))
  rw [C.repr] at y
  have q := Nat.mul_le_mul_left (B^j) (base_width (B := B) r)
  unfold width
  unfold loc
  linarith only [y,q,Nat.zero_le (B^j)]

end Canopy
end Gap

end PD3
