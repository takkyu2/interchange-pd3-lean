module

public import PD3.MatchPaid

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

def ticket (P : Panel Ω s m) (α : Fin 3) (k : Key s m) (z : Vec) (y : Ω) :=
  let x := (P.src y).2.2
  let l := (P.src y).2.1
  toll (sample P.setup x.1) (direction α) (electric P.setup α x.1)
    (shift P.setup l α x.1) (Pool.anchor P.setup l α (moveRoot z x)) (k.idAt x)

def paired (A : Setup) (α : Fin 3) (k : Key s m)
    (x : Root n s m) (f : Vertex n s m → ℝ) (t : ℝ) :=
  pairedRow A α k false x f t + pairedRow A α k true x f t +
    2 * adjust (sample A x.1) (direction α) (k.idAt x) *
      (f (k.start x false) - f (k.start x true))

theorem ticket_eq (a : P.Wide) (e : P.Fits D R) (y : Ω) (w : P.keep y)
    (α : Fin 3) (k : Key s m) (z : Vec) :
    P.ticket α k z y = P.earnedAt α k false z y + P.earnedAt α k true z y +
      P.redrawAt α k y := by
  let x := (P.src y).2.2
  let i := k.idAt x
  have v := sample_thin (a y) (e y w).1.1
  have p : ((sample P.setup x.1).C.edge i).x = place x (k.pos false) := k.on_left x
  have q : ((sample P.setup x.1).C.edge i).y = place x (k.pos true) := k.on_right x
  dsimp only [ticket,earnedAt,redrawAt,initial]
  rw [toll_pair _ _ _ _ v,Probe.Layout.jumpAt,sub_sub_sub_cancel_right]
  dsimp only [i,x] at p q
  rw [p,q]
  rfl

theorem Uses.ticket_idle (u : P.Uses D R ω l x) (a : P.Wide) (h : k.inside R)
    (v : k.bit x ≠ true) (α : Fin 3) (z : Vec) : P.mix (P.ticket α k z) ω = 0 := by
  refine Eq.trans (P.mix_eq (g := fun _ => 0) fun y e w => ?_) (P.mix_const _ ω)
  exact idle_toll _ _ _ _ (sample_thin (a y) (u.1 y w).1.1)
    (mt ((k.seen (u.see e) h (by have := u.large; omega)).1.trans ·) v)

theorem Uses.ticket_mix (u : P.Uses D R ω l x) (a : P.Wide) (m : P.Near R)
    (h : k.inside R) (v : k.bit x = true) (α : Fin 3) (z : Vec) (c : ℝ) :
    P.mix (P.ticket α k z) ω +
      2 * flow (sample P.setup x.1) (direction α) (k.idAt x) * (c - P.mix (P.slopeAt α z) ω) =
    paired P.setup α k x (P.render α ω x) c := by
  have w : Thin (sample P.setup x.1) x.1.2.1 P.setup.p := by
    obtain ⟨_,_,_,_,_,_,_,_,p,q,_⟩ := a ω
    exact ⟨u.2.1.1.2,rfl,p,q⟩
  have p : ((sample P.setup x.1).C.edge (k.idAt x)).x = place x (k.pos false) := k.on_left x
  have q : ((sample P.setup x.1).C.edge (k.idAt x)).y = place x (k.pos true) := k.on_right x
  rw [P.mix_eq (fun y _ b => ticket_eq a u.1 y b α k z),mix_plus,mix_plus,
    u.earned_mix a m h v,u.earned_mix a m h v,u.redraw_mix h v,
    flow_pair _ _ w,p,q]
  unfold paired pairedRow Key.start
  ring

end Panel
end Gap.Sync

end PD3
