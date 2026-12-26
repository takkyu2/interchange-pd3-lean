module

public import PD3.TagConcentration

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
def DualFixed (A : Setup) (l : List (Indices 3 n s m)) (d α : Fin 3)
    (o : draw n s m) (c : Vertex n s m → ℝ) :=
  played (sample A o) (direction d) c = 0 ∧
  ∀ z ∉ (sample A o).unmarked, (Adherent A l (o,z.2) → c z = 0) ∧
    ∀ y, (tor n).dist z.2 y ≤ 1 →
      |electric A α o z - Pool.anchor A l α (o,y) - c z| ≤ distance A l α (o,z.2)

def dualShift (A : Setup) (l : List (Indices 3 n s m)) (d α : Fin 3) (o : draw n s m) :=
  if g : ∃ c, DualFixed A l d α o c then g.choose else 0

theorem dualShift_spec (a : Ready A l) (w : Pool.usable A l o) (d α : Fin 3) :
    DualFixed A l d α o (dualShift A l d α o) := by
  have edges (j) : (sample A o).C.edge j ∈ (tor n).edges :=
    mem_image.mpr ⟨j.2.1,mem_univ _,rfl⟩
  have v := (chosen a w).2
  obtain ⟨g,u,m₀,b,n₀,f,c,hs,hp,hf,hq,_⟩ := a
  obtain ⟨c,d₁,y⟩ := cancel_loops (world n) (sample A o) g u (by omega) b hq edges
    v (sectioned_table n₀ d _ rfl) (electric A α o)
  have j : ∃ c, DualFixed A l d α o c := by
    refine ⟨c,d₁,fun z hz => ⟨fun t => (y z hz).1 (t w _ hz).1,fun p hp => ?_⟩⟩
    rw [Pool.anchor,ite_eq_left w,distance,ite_eq_left w]
    exact (y z hz).2 p hp
  rw [dualShift,dite_eq_left j]
  exact j.choose_spec

def dualScore (A : Setup) (l : List (Indices 3 n s m)) (d α : Fin 3) (t : ℝ) (x : Root n s m) :=
  if Pool.usable A l x.1 then ∑ i, toll (sample A x.1) (direction d) (electric A α x.1)
    (dualShift A l d α x.1) t (pinAt x.2 i)
  else 0

theorem dualScore_change (A : Setup) (l : List (Indices 3 n s m)) (d α : Fin 3)
    (t a : ℝ) (x : Root n s m) :
    dualScore A l d α t x = dualScore A l d α a x + 2 * liveFlow A l d x * (t-a) := by
  unfold dualScore liveFlow
  by_cases w : Pool.usable A l x.1
  · simp only [ite_eq_left w,toll_move _ _ _ _ t a,sum_add_distrib,← sum_mul,← mul_sum,
      pin_flow w]
  simp [w]

def dualBase (A : Setup) (d α : Fin 3) (o : draw n s m) :=
  let U := sample A o
  freshEnergy U.bare U.p (U.bias (direction d)) +
    2*destination U (direction d) (electric A α o)

def dualIncome (A : Setup) (l : List (Indices 3 n s m)) (d α : Fin 3) (o : draw n s m) :=
  if Pool.usable A l o then dualBase A d α o else 0

theorem dualScore_sum (a : Ready A l) (d α : Fin 3) (o : draw n s m) :
    (∑ x, dualScore A l d α 0 (o,x)) = dualIncome A l d α o := by
  by_cases w : Pool.usable A l o
  · simp only [dualScore,dualIncome,ite_eq_left w]
    rw [pin_sum,toll_sum _ _ _ _ (dualShift_spec a w d α).1]
    rfl
  simp [dualScore,dualIncome,w]

end Panel
end Gap.Sync

end PD3
