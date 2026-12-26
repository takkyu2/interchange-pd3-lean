module

public import PD3.Red

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j r H : ℕ} (C : Chart 3 N G)


def Centered (C : Chart 3 N G) :=
  ∀ z : Coord 3, Close (N/3) 0 z → C.root (C.proj z) = z

omit [DecidableEq X] in
theorem centered_chart (p : 0 < N) : ∃ D : Chart 3 N G, D.proj = C.proj ∧ Centered D := by
  let A x := ∃ z : Coord 3, Close (N/3) 0 z ∧ C.proj z = x
  let f x := if h : A x then Classical.choose h else C.root x
  have a (x) : C.proj (f x) = x ∧ Close N 0 (f x) := by
    unfold f
    split
    next h =>
      obtain ⟨u,t⟩ := Classical.choose_spec h
      exact ⟨t,u.mono (Nat.div_le_self ..)⟩
    exact ⟨C.repr _,C.height _⟩
  refine ⟨{C with root := f, repr := fun x => (a x).1,height := fun x => (a x).2},rfl,?_⟩
  intro z g
  change f (C.proj z) = z
  have u : A (C.proj z) := ⟨z,g,rfl⟩
  have l : Close (N/3) 0 (f (C.proj z)) := by
    rw [show f (C.proj z) = _ from dite_eq_left u]
    exact (Classical.choose_spec u).1
  exact C.short (by omega) (l.symm.tri g) (a _).1

def core := (cube (0 : Coord 3) (N/8)).image C.proj

theorem inside_large (p : 0 < N) : vol X ≤ 512*(core C).card := by
  have i : Set.InjOn C.proj ↑(cube (0 : Coord 3) (N/8)) :=
    fun _ x _ y => C.short (by omega) ((in_cube.mp x).symm.tri (in_cube.mp y))
  rw [core,card_image_of_injOn i,cube_card,C.vol_eq]
  have b : N ≤ 8*(2*(N/8)+1) := by omega
  have t := Nat.pow_le_pow_left b 3
  rw [mul_pow,show 8^3 = 512 by decide] at t
  exact_mod_cast t

def ray (u : Coord 3) (r : ℕ) :=
  (range (2*r+1)).image (fun j => C.proj (axis j + u))

omit [DecidableEq X] in
theorem ray_distance (u : Coord 3) {i j : ℕ} (h : i ≤ j) (b : 2*j < N) :
    G.dist (C.proj (axis i + u)) (C.proj (axis j + u)) = j-i := by
  have d : Close (j-i) (axis i) (axis j) := by
    intro l
    rw [axis,axis,abs_le]
    omega
  apply (C.project (d.translate u)).antisymm
  have t := (C.local_iff (d.translate u) (by omega)).mp (le_refl _) 0
  simp only [axis,Pi.add_apply,add_sub_add_right_eq_sub,abs_le] at t
  omega

theorem wide_ray (u : Coord 3) (b : 4*r < N) : Spans G r (ray C u r) := by
  intro x hx k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have d := mem_range.mp hi
  by_cases n : i ≤ r
  · exact ⟨_,mem_image.mpr ⟨i+k,mem_range.mpr (by omega),rfl⟩,by
      rw [ray_distance C u (by omega) (by omega)]; omega⟩
  exact ⟨_,mem_image.mpr ⟨i-k,mem_range.mpr (by omega),rfl⟩,by
    rw [C.symm,ray_distance C u (by omega) (by omega)]; omega⟩

theorem ray_start (u : Coord 3) (r : ℕ) : C.proj u ∈ ray C u r := by
  exact mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),by
    rw [show axis 0 = 0 from funext (fun _ => by simp [axis]),zero_add]⟩

theorem ray_close (c : Centered C) (u : Coord 3) (l : Close (N/8) 0 u)
    (b : 16*r ≤ N) {x : X} (v : x ∈ ray C u r) :
    Close (2*r) u (C.root x) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp v
  have g := mem_range.mp hi
  have a : Close (2*r) u (axis i + u) := by
    intro j
    simp only [Pi.add_apply,axis,abs_le]
    omega
  rw [c _ (l.extend a (by omega))]
  exact a

end Gap

end PD3
