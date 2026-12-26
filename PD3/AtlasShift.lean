module

public import PD3.Atlas

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


open Canopy

/- A shortest representative for every fibre, deduced just from the
local injectivity and volume of a chart. -/
omit [DecidableEq X] in
theorem middle_lift (n : 0 < N) (x : X) :
    ∃ u, C.proj u = x ∧ Close (N/2) 0 u := by
  let A := Icc (-((N/2:ℕ):ℤ)) ((N:ℤ) - 1 - (N/2:ℕ))
  let T := Fintype.piFinset (fun _ : Fin 3 => A)
  have k (v : Coord 3) (h : v ∈ T) (i : Fin 3) :
      -((N/2:ℕ):ℤ) ≤ v i ∧ v i ≤ (N:ℤ) - 1 - (N/2:ℕ) :=
    mem_Icc.mp (Fintype.mem_piFinset.mp h i)
  have d : Set.InjOn C.proj ↑T := by
    intro u hu v hv e
    refine C.short (show N-1 < N by omega) ?_ e
    intro i
    have := k u hu i
    have := k v hv i
    rw [abs_le]
    omega
  classical
  have a : A.card = N := by unfold A; rw [Int.card_Icc]; omega
  have m : T.image C.proj = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn d,C.volume]
    simp [T,Fintype.card_piFinset,a]
  obtain ⟨v,hv,e⟩ := mem_image.mp (m.symm ▸ mem_univ x : x ∈ T.image C.proj)
  refine ⟨v,e,fun i => ?_⟩
  have := k v hv i
  simp only [Pi.zero_apply,abs_le]
  omega

omit [DecidableEq X] in
theorem reroot (n : 0 < N) (x : X) (w : r ≤ N/2) :
    ∃ (D : Chart 3 N G) (u : Coord 3), D.proj = C.proj ∧ D.proj u = x ∧
      ∀ y, G.dist x y ≤ r → Close r u (D.root y) := by
  obtain ⟨u,e,b⟩ := middle_lift C n x
  have h (y) : ∃ z, C.proj z = y ∧ Close N 0 z ∧ (G.dist x y ≤ r → Close r u z) := by
    by_cases a : G.dist x y ≤ r
    · obtain ⟨z,f,k⟩ := C.lift u y (show G.dist (C.proj u) y ≤ r by rwa [e])
      exact ⟨z,f,b.extend k (by omega),fun _ => k⟩
    exact ⟨C.root y,C.repr y,C.height y,fun t => (a t).elim⟩
  choose z hz using h
  exact ⟨{C with root := z,repr := fun y => (hz y).1,height := fun y => (hz y).2.1},
    u,rfl,e,fun y => (hz y).2.2⟩

theorem same_witness {D : Chart 3 N G} (e : D.proj = C.proj) (B j : ℕ) (u : Coord 3) :
    D.witnesses B j u = C.witnesses B j u := by
  induction j generalizing u with
  | zero => simp only [Chart.witnesses,e]
  | succ j ih => simp only [Chart.witnesses,ih]

def blocked (B J R : ℕ) (O : Finset X) (x : X) := ∃ i ≤ J, shadow C B R i x O

theorem blocked_of_atom {D : Chart 3 N G} (e : D.proj = C.proj)
    {O : Finset X} {x : X} (m : j ≤ J) (b : atom D B R j x O) :
    blocked C B J R O x := by
  obtain ⟨u,l,T,t,h⟩ := b
  rw [same_witness C e] at t
  refine ⟨j,m,u,mem_biUnion.mpr ⟨D.root x,mem_filter.mpr ⟨in_cube.mpr (D.height x),?_⟩,l⟩,T,t,h⟩
  rw [← e,D.repr]

theorem usable {D : Chart 3 N G} (e : D.proj = C.proj)
    {O : Finset X} {x : X} (h : ¬blocked C B J R O x) :
    ¬D.irregular B J R O x := by
  intro b
  obtain ⟨j,m,a⟩ := obstacle_atom D b
  exact h (blocked_of_atom C e m a)

end Gap

end PD3
