module

public import PD3.MatchSignal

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

structure Key (s : ℝ) (m : ℕ) where
  time : Tick s m
  origin : Vec
  axis : Fin 3

namespace Key
variable (k : Key s m)
def pos (r : Bool) := if r then stride k.axis 1 + k.origin else k.origin
def idAt (x : Root n s m) := gate x k.time k.origin k.axis
def bit (x : Root n s m) := x.1.2.1 (k.idAt x)
def trueBit (x : Root n s m) := x.1.2.2 (k.idAt x)
def inside (R : ℕ) := ∀ r, Close R 0 (k.pos r)
def adjustedBit (A : Setup) (x : Root n s m) (b : Bool) := fires (sample A x.1) (k.idAt x) b
def landing (A : Setup) (x : Root n s m) (r b : Bool) :=
  k.pos (if k.adjustedBit A x b then !r else r)

theorem id_time (x : Root n s m) : tick (k.idAt x) = k.time := rfl

theorem on_left (x : Root n s m) :
    ((table n s m).edge (k.idAt x)).x = place x (k.pos false) := rfl

theorem on_right (x : Root n s m) :
    ((table n s m).edge (k.idAt x)).y = place x (k.pos true) :=
  gate_right ..

theorem on_edge (x : Root n s m) (r : Bool) :
    ((table n s m).edge (k.idAt x)).Touch (place x (k.pos r)) := by
  cases r
  · exact Or.inl (k.on_left x).symm
  exact Or.inr (k.on_right x).symm

theorem on_flag (u : k.bit x = true) (r : Bool) :
    touchAt x (k.pos r) (k.idAt x) = true := contact_iff.mpr ⟨u,k.on_edge x r⟩

theorem swap_pos (x : Root n s m) (r : Bool) :
    Equiv.swap ((table n s m).edge (k.idAt x)).x ((table n s m).edge (k.idAt x)).y
      (place x (k.pos r)) = place x (k.pos (!r)) := by
  cases r
  · rw [← k.on_left,Equiv.swap_apply_left,k.on_right]; rfl
  rw [← k.on_right,Equiv.swap_apply_right,k.on_left]; rfl

theorem land (A : Setup) (x : Root n s m) (r b : Bool) :
    branch (sample A x.1) b (k.idAt x,place x (k.pos r)) =
      ((table n s m).circuit.next (k.idAt x),place x (k.landing A x r b)) := by
  rw [branch_eq,landing,adjustedBit]
  split
  · exact Prod.ext rfl (k.swap_pos x r)
  rfl

theorem lock (A : Setup) (x : Root n s m) :
    k.idAt x ∈ (sample A x.1).locked ↔
      ∃ r, (k.idAt x,place x (k.pos r)) ∈ (sample A x.1).unmarked := by
  rw [Probe.locked,Probe.exposed_at]
  constructor
  · rintro ⟨v,p,h⟩
    rcases p with rfl | rfl
    · exact ⟨false,by rw [← k.on_left];exact h⟩
    exact ⟨true,by rw [← k.on_right];exact h⟩
  rintro ⟨r,h⟩
  exact ⟨_,k.on_edge x r,h⟩

theorem between (r b : Bool) : Close 1 (k.pos r) (k.pos b) := by
  cases r <;> cases b
  · exact Close.refl _ _
  · exact step_close _ _
  · exact (step_close _ _).symm
  exact Close.refl _ _

theorem around (u : Close R 0 (k.pos r)) : k.inside (R+1) :=
  fun b => u.tri (k.between r b)

theorem from_touch (u : touchAt x z i = true) :
    ∃ (k : Key s m) (r : Bool), i = k.idAt x ∧ z = k.pos r ∧ k.bit x = true := by
  obtain ⟨f,h⟩ := contact_iff.mp u
  obtain ⟨v,d,_,c,w⟩ := gate_incidence x z i h
  let k : Key s m := ⟨tick i,v,d⟩
  have b : k.bit x = true := (congrArg x.1.2.1 w).trans f
  exact c.elim (fun p => ⟨k,false,w.symm,p,b⟩) (fun p => ⟨k,true,w.symm,p,b⟩)
end Key

namespace Key
variable (k : Key s m)

def start (x : Root n s m) (r : Bool) := (k.idAt x,place x (k.pos r))
def finish (A : Setup) (x : Root n s m) (r b : Bool) := branch (sample A x.1) b (k.start x r)
def fee (A : Setup) (α : Fin 3) (x : Root n s m) (r b : Bool) :=
  (sample A x.1).bias (direction α) (k.start x r) (k.finish A x r b)

def delta (A : Setup) (α : Fin 3) (x : Root n s m) (r b : Bool) :=
  electric A α x.1 (k.finish A x r b) - electric A α x.1 (k.start x r)

theorem delta_eq (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3) (x : Root n s m)
    (r b : Bool) :
    k.delta A α x r b = adjusted A l α x (k.finish A x r b) - adjusted A l α x (k.start x r) :=
  (relative_delta (sample A x.1) (direction α) _ (fun _ => b) _).symm

theorem rate (A : Setup) (u : k.bit x = true) :
    (sample A x.1).p (k.idAt x) = Law.coin A.p := by
  change Law.coin (if k.bit x then A.p else 0) = _
  rw [ite_eq_left u]

theorem law (p : Sound A l D R x) (v : k.inside R)
    (u : k.bit x = true) (α : Fin 3) (r : Bool) :
    (Law.coin A.p).E (fun b => k.fee A α x r b + k.delta A α x r b) = 0 := by
  have t := relative_law (sample A x.1) (direction α) p.1.2 (anchor A l α x)
    (no_pin p (v r) (k.idAt x))
  rw [← k.rate A u]
  exact Eq.trans ((Law.congr _ fun b => by
    rw [k.delta_eq A l,← add_sub_assoc];rfl)) t
end Key

end Gap.Sync

end PD3
