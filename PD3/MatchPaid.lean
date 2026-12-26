module

public import PD3.MatchBook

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

def earnedAt (P : Panel Ω s m) (α : Fin 3) (k : Key s m) (r : Bool) (z : Vec) (y : Ω) :=
  let x := (P.src y).2.2
  let l := (P.src y).2.1
  earned (sample P.setup x.1) (direction α) (electric P.setup α x.1)
    (shift P.setup l α x.1) (Pool.anchor P.setup l α (moveRoot z x)) (k.start x r)

def pairedRow (A : Setup) (α : Fin 3) (k : Key s m) (r : Bool)
    (x : Root n s m) (f : Vertex n s m → ℝ) (t : ℝ) :=
  (Law.coin A.p).E (fun b => 2 * k.fee A α x r b * (f (k.finish A x r b) - f (k.start x r))) +
    2 * realized (sample A x.1) (direction α) (k.start x r) * (f (k.start x r) - t)

theorem Uses.earned_mix (u : P.Uses D R ω l x) (a : P.Wide) (m : P.Near R)
    (h : k.inside R) (v : k.bit x = true) (α : Fin 3) (r : Bool) (z : Vec) :
    P.mix (P.earnedAt α k r z) ω =
      pairedRow P.setup α k r x (P.render α ω x) (P.mix (P.slopeAt α z) ω) := by
  let B := realized (sample P.setup x.1) (direction α) (k.start x r)
  let G b y := k.fee P.setup α x r b ^ 2 +
    2 * k.fee P.setup α x r b * P.changeAt α k r b y
  have c : P.mix (P.earnedAt α k r z) ω =
      P.mix (fun y => (Law.coin P.setup.p).E (fun b => G b y) +
        2*B * P.proper α k r z y) ω := by
    refine P.mix_eq fun y e j => ?_
    have t := (k.seen (u.see e) h (by have := u.large; omega)).1.symm.trans v
    dsimp only [earnedAt,earned]
    rw [u.realized_pair h v α r y e j]
    refine congrArg (· + 2*B * P.proper α k r z y) ?_
    rw [← k.rate P.setup t]
    refine Law.congr _ fun b => ?_
    unfold G
    rw [k.fee_pair u.2.1 (u.1 y j).1 (u.see e) (u.room j) h v α r b]
    rfl
  rw [c,mix_plus,← mix_mean P _ G,pairedRow,mix_times]
  congr 1
  · refine Law.congr _ fun b => ?_
    unfold G
    rw [mix_plus,mix_const,zero_add,mix_times,u.change_render h v]
  by_cases d : k.start x r ∈ (sample P.setup x.1).unmarked
  · unfold B
    rw [realized_eq,ite_eq_left d,mul_zero,zero_mul,zero_mul]
  rw [u.proper_eq a m h v α r z d]

theorem Uses.adjust_pair (u : P.Uses D R ω l x) (h : k.inside R)
    (v : k.bit x = true) (α : Fin 3) (y : Ω)
    (e : P.window y = P.window ω) (a : P.keep y) :
    adjust (sample P.setup (P.src y).2.2.1) (direction α) (k.idAt (P.src y).2.2) =
      adjust (sample P.setup x.1) (direction α) (k.idAt x) := by
  have t := k.seen (u.see e) h (by have := u.large; omega)
  let b := (P.src y).2.2
  have lock : k.idAt x ∈ (sample P.setup x.1).locked ↔
      k.idAt b ∈ (sample P.setup b.1).locked := by
    rw [k.lock,k.lock]
    exact exists_congr (k.agreement u.2.1 (u.1 y a).1 (u.see e) (u.room a) h v)
  unfold adjust
  rw [k.rate P.setup v,k.rate P.setup (t.1.symm.trans v)]
  have e' : (sample P.setup x.1).w (k.idAt x) = (sample P.setup b.1).w (k.idAt b) := t.2
  simp only [GateCharge.off,lock,e']
  rfl

def redrawAt (P : Panel Ω s m) (α : Fin 3) (k : Key s m) (y : Ω) :=
  let x := (P.src y).2.2
  2 * adjust (sample P.setup x.1) (direction α) (k.idAt x) *
    (P.initial α k false y - P.initial α k true y)

theorem Uses.redraw_mix (u : P.Uses D R ω l x) (h : k.inside R) (v : k.bit x = true)
    (α : Fin 3) :
    P.mix (P.redrawAt α k) ω =
      2 * adjust (sample P.setup x.1) (direction α) (k.idAt x) *
        (P.render α ω x (k.start x false) - P.render α ω x (k.start x true)) := by
  rw [P.mix_eq (g := fun y =>
    2 * adjust (sample P.setup x.1) (direction α) (k.idAt x) *
      (P.initial α k false y - P.initial α k true y))
      (fun y e a => by dsimp only [redrawAt]; rw [u.adjust_pair h v α y e a]),
    mix_times,mix_minus]
  by_cases d : k.idAt x ∈ (sample P.setup x.1).locked
  · simp [adjust,GateCharge.off,d]
  rw [k.lock,not_exists] at d
  rw [u.initial_eq h v α false (d false),u.initial_eq h v α true (d true)]

end Panel
end Gap.Sync

end PD3
