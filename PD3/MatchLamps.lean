module

public import PD3.MatchClear

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

def place (x : Root n s m) (u : Vec) := atPos u x.2

def gate (x : Root n s m) (a : Tick s m) (u : Vec) (d : Fin 3) :=
  key a (outgoing (place x u) d)

def See (H : ℕ) (x : Root n s m) (y : Root t s m) :=
  view moveRoot lamps H x = view moveRoot lamps H y

theorem See.symm (e : See H x y) : See H y x := Eq.symm e

theorem See.one (e : See H x y) (h : Close H 0 u) (a : Tick s m) (d : Fin 3) :
    x.1.2.1 (gate x a u d) = y.1.2.1 (gate y a u d) ∧
    x.1.2.2 (gate x a u d) = y.1.2.2 (gate y a u d) := by
  let j : Button s m := (a.1,d,a.2)
  have f := congrFun (show view moveRoot lamps H x = view moveRoot lamps H y from e)
    ⟨u,in_cube.mpr h⟩
  exact ⟨congrFun (congrArg Prod.fst f) j,congrFun (congrArg Prod.snd f) j⟩

theorem gate_tick (x : Root n s m) (a : Tick s m) (u : Vec) (d : Fin 3) :
    tick (gate x a u d) = a := rfl

theorem gate_left (x : Root n s m) (a : Tick s m) (u : Vec) (d : Fin 3) :
    ((table n s m).edge (gate x a u d)).x = place x u := rfl

theorem step_forward (x : Point 3 n) (d : Fin 3) :
    (bond (outgoing x d)).y = atPos (stride d 1) x := by
  rw [lands_step]
  change project n _ = project n _
  congr 1
  ext i
  by_cases e : i = d
  · simp [e,stride,add_comm]
  simp only [bump_ne _ e,Pi.add_apply,stride,ite_eq_right e,zero_add]

theorem gate_right (x : Root n s m) (a : Tick s m) (u : Vec) (d : Fin 3) :
    ((table n s m).edge (gate x a u d)).y = place x (stride d 1 + u) := by
  change (bond (outgoing (atPos u x.2) d)).y = _
  rw [step_forward,at_add]
  rfl

theorem step_close (u : Vec) (d : Fin 3) : Close 1 u (stride d 1 + u) := by
  simpa only [zero_add] using (stride_small d 1).translate u

theorem gate_source (x : Root n s m) (i : Indices 3 n s m)
    (e : ((table n s m).edge i).x = place x u) :
    gate x (tick i) u i.2.1.val.2 = i := by
  unfold gate
  rw [← e]
  change key (tick i) (outgoing (bond i.2.1).x _) = _
  rw [recover]
  rfl

theorem gate_incidence (x : Root n s m) (z : Vec) (i : Indices 3 n s m)
    (h : ((table n s m).edge i).Touch (place x z)) :
    ∃ u d, Close 1 z u ∧ (z = u ∨ z = stride d 1 + u) ∧ gate x (tick i) u d = i := by
  rcases h with b|b
  · exact ⟨z,_,Close.refl 1 z,Or.inl rfl,gate_source x i b.symm⟩
  let d := i.2.1.val.2
  let u := -stride d 1 + z
  have e : z = stride d 1 + u := by simp [u]
  have a : ((table n s m).edge i).x = place x u := by
    apply (at_bij n (stride d 1)).1
    have k : atPos (stride d 1) (place x u) = place x z := by
      rw [place,at_add,← e];rfl
    rw [k]
    change atPos (stride d 1) (bond i.2.1).x = _
    rw [← step_forward,b]
    change (bond (outgoing (bond i.2.1).x i.2.1.val.2)).y = (bond i.2.1).y
    rw [recover]
  exact ⟨u,d,e.symm ▸ (step_close u d).symm,Or.inr e,gate_source x i a⟩

def Regular (x : Root n s m) :=
  Serial x.1.2.1 ∧ ∀ i, x.1.2.2 i = true → x.1.2.1 i = true

theorem regular {A : Setup} {l : List (Indices 3 n s m)} {D : Depth}
    (c : Clear D R x) (v : Pool.usable A l x.1) : Regular x :=
  ⟨c.1,fun _ u => Flags.status v.2 u⟩

theorem Regular.active (g : Regular x) (b : tick i = tick j)
    (f : x.1.2.2 i = true) (h : x.1.2.2 j = true) : i = j :=
  g.1.unique b (g.2 i f) (g.2 j h)

end Gap.Sync

end PD3
