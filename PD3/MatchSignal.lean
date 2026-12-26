module

public import PD3.MatchBias
public import PD3.MatchSound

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

def adjusted (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (x : Root n s m) :=
  relative (sample A x.1) (direction α) (anchor A l α x)

def value (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (x : Root n s m) (z : Vec) (i : Indices 3 n s m) :=
  adjusted A l α x (i,place x z)

def signal (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (x : Root n s m) (z : Vec) :=
  record (table n s m) (touchAt x z) (value A l α x z)

def index (x : Root n s m) (z : Vec) :=
  stamp (table n s m) (touchAt x z)

theorem no_pin (w : Sound A l D R x) (h : Close R 0 z) (i : Indices 3 n s m) :
    (i,place x z) ∉ (sample A x.1).P := by
  unfold Probe.P Gap.pins Pool.sample
  rw [Harmonic.sites_base w.nonempty]
  exact fun q => w.2.2 z h ((in_face ..).mp q).2

theorem signal_flat (w : Sound A l D R x) (h : Close R 0 z) (α : Fin 3) :
    Still (table n s m) (touchAt x z) (value A l α x z) := by
  intro i v
  exact relative_idle (sample A x.1) (direction α) w.1.2 rfl
    (mt contact_iff.mpr v) _ (no_pin w h i)

theorem signal_read (w : Sound A l D R x) (h : Close R 0 z)
    (α : Fin 3) (i : Indices 3 n s m) :
    signal A l α x z (index x z i) = value A l α x z i :=
  record_read _ (signal_flat w h α) i

theorem signal_dead (w : Sound A l D R x) (h : Close R 0 z) (α : Fin 3)
    (v : (i,place x z) ∈ (sample A x.1).unmarked) :
    signal A l α x z (index x z i) = 0 := by
  rw [signal_read w h]
  exact relative_dead (sample A x.1) (direction α) w.1.2 _ v

theorem signal_closed (w : Sound A l D R x) (h : Close R 0 z) (α : Fin 3) :
    signal A l α x z (hits (touchAt x z) (table n s m).order) =
      signal A l α x z 0 := record_closed _ (signal_flat w h α)

theorem index_read (p : Sound A l D R x) (q : Sound A L D R y)
    (v : See H x y) (f : R+1 ≤ H) (h : Close R 0 z) (α : Fin 3)
    {j : Indices 3 t s m} (e : tick i = tick j)
    (u : x.1.2.1 i = true) (w : y.1.2.1 j = true) :
    signal A L α y z (index x z i) = value A L α y z j := by
  rw [index,stamp_pair p.reg q.reg v h f e u w]
  exact signal_read q h _ _

theorem index_next (p : Sound A l D R x) (q : Sound A L D R y)
    (v : See H x y) (f : R+1 ≤ H) (h : Close R 0 z) (α : Fin 3)
    {j : Indices 3 t s m} (e : tick i = tick j)
    (u : touchAt x z i = true) (w : touchAt y z j = true) :
    signal A L α y z (index x z ((table n s m).circuit.next i)) =
      value A L α y z ((table t s m).circuit.next j) := by
  have a₀ := signal_closed q h α
  rw [← all_sync p.reg q.reg v h f] at a₀
  rw [index,stamp_next _ a₀,ite_eq_left u,
    stamp_pair p.reg q.reg v h f e (contact_iff.mp u).1 (contact_iff.mp w).1]
  exact record_after _ (signal_flat q h α) w

theorem index_idle (p : Sound A l D R x) (q : Sound A L D R y)
    (v : See H x y) (f : R+1 ≤ H) (h : Close R 0 z) (α : Fin 3)
    (u : touchAt x z i ≠ true) :
    signal A L α y z (index x z i) =
    signal A L α y z (index x z ((table n s m).circuit.next i)) := by
  have a₀ := signal_closed q h α
  rw [← all_sync p.reg q.reg v h f] at a₀
  exact stamp_same _ a₀ u

end Gap.Sync

end PD3
