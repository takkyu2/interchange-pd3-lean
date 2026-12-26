module

public import PD3.MatchLoop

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

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

open Canopy
def Fixed (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (o : draw n s m) (c : Vertex n s m → ℝ) :=
  played (sample A o) (direction α) c = 0 ∧
  ∀ z ∉ (sample A o).unmarked, (Adherent A l (o,z.2) → c z = 0) ∧
    ∀ y, (tor n).dist z.2 y ≤ 1 →
      |electric A α o z - Pool.anchor A l α (o,y) - c z| ≤ distance A l α (o,z.2)

def shift (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3) (o : draw n s m) :=
  if g : ∃ c, Fixed A l α o c then g.choose else 0

theorem shift_spec (a : Ready A l) (w : Pool.usable A l o) (α : Fin 3) :
    Fixed A l α o (shift A l α o) := by
  have edges (j) : (sample A o).C.edge j ∈ (tor n).edges :=
    mem_image.mpr ⟨j.2.1,mem_univ _,rfl⟩
  have v := (chosen a w).2
  obtain ⟨g,u,m₀,b,n₀,f,c,hs,hp,hf,hq,_⟩ := a
  obtain ⟨c,d,y⟩ := cancel_loops (world n) (sample A o) g u (by omega) b hq edges
    v (sectioned_table n₀ α _ rfl) (electric A α o)
  have j : ∃ c, Fixed A l α o c := by
    refine ⟨c,d,fun z hz => ⟨fun t => (y z hz).1 (t w _ hz).1,fun p hp => ?_⟩⟩
    rw [Pool.anchor,ite_eq_left w,distance,ite_eq_left w]
    exact (y z hz).2 p hp
  rw [shift,dite_eq_left j]
  exact j.choose_spec

end Panel
end Gap.Sync

end PD3
