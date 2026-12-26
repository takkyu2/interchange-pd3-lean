module

public import PD3.MatchKey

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

namespace Key
variable (k : Key s m)

theorem cost (A : Setup) (α : Fin 3) (x : Root n s m) (r b : Bool) :
    k.fee A α x r b =
      if k.start x r ∈ (sample A x.1).unmarked then 0 else
        if k.adjustedBit A x b then
          (if r then -ind (k.axis = α) else ind (k.axis = α)) else 0 := by
  rw [fee,Probe.bias,mask]
  split
  · rfl
  have dir : direction α (k.idAt x) = ind (k.axis = α) := rfl
  let w := (table n s m).edge (k.idAt x)
  have l : place x (k.pos false) = w.x := (k.on_left x).symm
  have u : place x (k.pos true) = w.y := (k.on_right x).symm
  rw [finish,start,k.land]
  change GateCharge.signed w (if place x (k.pos r) = place x (k.landing A x r b) then
    0 else direction α (k.idAt x)) (place x (k.pos r)) = _
  cases r <;> cases j : k.adjustedBit A x b <;>
    simp [GateCharge.signed,landing,dir,j,l,u,w.ne,w.ne.symm]

theorem seen (e : See H x y) (v : k.inside R) (g : R ≤ H) :
    k.bit x = k.bit y ∧ k.trueBit x = k.trueBit y :=
  e.one ((v false).mono g) k.time k.axis

theorem agreement (p : Sound A l D R x) (q : Sound A L D R y)
    (e : See H x y) (h : Room D R H n t) (v : k.inside R)
    (u : k.bit x = true) (r : Bool) :
    k.start x r ∈ (sample A x.1).unmarked ↔ k.start y r ∈ (sample A y.1).unmarked := by
  have a := h.1
  unfold Depth.span at a
  exact dead_pair p q e h (v r) ((k.id_time x).trans (k.id_time y).symm) u
    ((k.seen e v (by omega)).1.symm.trans u)

theorem fires_pair (p : Sound A l D R x) (q : Sound A L D R y)
    (e : See H x y) (h : Room D R H n t) (v : k.inside R)
    (u : k.bit x = true) (b : Bool) :
    k.adjustedBit A x b = k.adjustedBit A y b := by
  have a := h.1
  unfold Depth.span at a
  have lock : k.idAt x ∈ (sample A x.1).locked ↔ k.idAt y ∈ (sample A y.1).locked := by
    rw [k.lock,k.lock]
    exact exists_congr (k.agreement p q e h v u)
  change (if k.idAt x ∈ (sample A x.1).locked then k.trueBit x else b) =
    if k.idAt y ∈ (sample A y.1).locked then k.trueBit y else b
  simp only [lock,(k.seen e v (by omega)).2]

theorem fee_pair (p : Sound A l D R x) (q : Sound A L D R y)
    (e : See H x y) (h : Room D R H n t) (v : k.inside R)
    (u : k.bit x = true) (α : Fin 3) (r b : Bool) :
    k.fee A α x r b = k.fee A α y r b := by
  simp only [k.cost,k.agreement p q e h v u,k.fires_pair p q e h v u]

theorem delta_pair (p : Sound A l D R x) (q : Sound A L D R y)
    (e : See H x y) (h : Room D R H n t) (v : k.inside R)
    (u : k.bit x = true) (α : Fin 3) (r b : Bool) :
    signal A L α y (k.landing A x r b)
        (index x (k.landing A x r b) ((table n s m).circuit.next (k.idAt x))) -
      signal A L α y (k.pos r) (index x (k.pos r) (k.idAt x)) = k.delta A α y r b := by
  have a := h.1
  unfold Depth.span at a
  have z : R+1 ≤ H := by omega
  have w := ((k.seen e v (by omega)).1.symm.trans u)
  have j := (k.id_time x).trans (k.id_time y).symm
  rw [k.delta_eq A L,finish,start,k.land,landing,landing,← k.fires_pair p q e h v u]
  exact congrArg₂ (· - ·)
    (index_next p q e z (v (if k.adjustedBit A x b then !r else r)) α j (k.on_flag u _) (k.on_flag w _))
    (index_read p q e z (v r) α j u w)

end Key

end Gap.Sync

end PD3
