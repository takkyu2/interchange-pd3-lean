module

public import PD3.BlendPaid
public import PD3.BlendCost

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
def dualTicket (P : Panel Ω s m) (ι α : Fin 3) (k : Key s m) (z : Vec) (y : Ω) :=
  let x := (P.src y).2.2
  let l := (P.src y).2.1
  toll (sample P.setup x.1) (direction ι) (electric P.setup α x.1)
    (dualShift P.setup l ι α x.1) (Pool.anchor P.setup l α (moveRoot z x)) (k.idAt x)

theorem dualTicket_eq (a : P.Wide) (e : P.Fits D R) (y : Ω) (w : P.keep y)
    (ι α : Fin 3) (k : Key s m) (z : Vec) :
    P.dualTicket ι α k z y = P.dualEarned ι α k false z y + P.dualEarned ι α k true z y +
      P.dualRedraw ι α k y := by
  let x := (P.src y).2.2
  let i := k.idAt x
  have v := sample_thin (a y) (e y w).1.1
  have p : ((sample P.setup x.1).C.edge i).x = place x (k.pos false) := k.on_left x
  have q : ((sample P.setup x.1).C.edge i).y = place x (k.pos true) := k.on_right x
  dsimp only [dualTicket,dualEarned,dualRedraw,initial]
  rw [toll_pair _ _ _ _ v,Probe.Layout.jumpAt,sub_sub_sub_cancel_right]
  dsimp only [i,x] at p q
  rw [p,q]
  rfl

theorem Uses.dualTicket_idle (u : P.Uses D R ω l x) (a : P.Wide) (h : k.inside R)
    (v : k.bit x ≠ true) (ι α : Fin 3) (z : Vec) : P.mix (P.dualTicket ι α k z) ω = 0 := by
  refine Eq.trans (P.mix_eq (g := fun _ => 0) fun y e w => ?_) (P.mix_const _ ω)
  exact idle_toll _ _ _ _ (sample_thin (a y) (u.1 y w).1.1)
    (mt ((k.seen (u.see e) h (by have := u.large; omega)).1.trans ·) v)

theorem Uses.dualTicket_mix (u : P.Uses D R ω l x) (a : P.Wide) (m : P.Near R)
    (h : k.inside R) (v : k.bit x = true) (ι α : Fin 3) (z : Vec) (c : ℝ) :
    P.mix (P.dualTicket ι α k z) ω +
      2 * flow (sample P.setup x.1) (direction ι) (k.idAt x) * (c - P.mix (P.slopeAt α z) ω) =
    paired P.setup ι k x (P.render α ω x) c := by
  have w : Thin (sample P.setup x.1) x.1.2.1 P.setup.p := by
    obtain ⟨_,_,_,_,_,_,_,_,p,q,_⟩ := a ω
    exact ⟨u.2.1.1.2,rfl,p,q⟩
  have p : ((sample P.setup x.1).C.edge (k.idAt x)).x = place x (k.pos false) := k.on_left x
  have q : ((sample P.setup x.1).C.edge (k.idAt x)).y = place x (k.pos true) := k.on_right x
  rw [P.mix_eq (fun y _ b => dualTicket_eq a u.1 y b ι α k z),mix_plus,mix_plus,
    u.dual_earned_mix a m h v,u.dual_earned_mix a m h v,u.dual_redraw_mix h v,
    flow_pair _ _ w,p,q]
  unfold paired pairedRow Key.start
  ring

theorem Uses.read_dual {d₀ : ℝ} (u : P.Uses D R ω l x) (a : P.Wide) (m : P.Near R) (b : Ready P.setup l)
    (h : k.inside R) (ι α : Fin 3) (z : Vec) (q : 0 ≤ d₀)
    (p : Low P.setup x k (P.render α ω x) (P.target α z ω) d₀) :
    |P.mix (P.dualTicket ι α k z) ω +
      2 * flow (sample P.setup x.1) (direction ι) (k.idAt x) * P.discrepancy α z ω| ≤
        16 * d₀ := by
  by_cases g : k.bit x = true
  · rw [discrepancy,u.dualTicket_mix a m h g]
    exact paired_le p q ι
  rw [u.dualTicket_idle a h g,idle_flow _ _ (sample_thin b u.2.1.1) g,mul_zero,zero_mul,
    add_zero,abs_zero]
  positivity

def emptyTicket (P : Panel Ω s m) (ι : Fin 3) (k : Key s m) (y : Ω) :=
  let x := (P.src y).2.2
  toll (sample P.setup x.1) (direction ι) 0 0 0 (k.idAt x)

theorem blank_eval (v : Thin (sample A x.1) x.1.2.1 A.p) (ι : Fin 3)
    (h : k.bit x = true) :
    toll (sample A x.1) (direction ι) 0 0 0 (k.idAt x) =
      (Law.coin A.p).E (fun b => k.fee A ι x false b ^ 2) +
      (Law.coin A.p).E (fun b => k.fee A ι x true b ^ 2) := by
  rw [toll_pair _ _ _ _ v,Probe.Layout.jumpAt]
  simp only [Pi.zero_apply,sub_zero,mul_zero,add_zero,earned,← k.rate A h]
  have p : ((sample A x.1).C.edge (k.idAt x)).x = place x (k.pos false) := k.on_left x
  have q : ((sample A x.1).C.edge (k.idAt x)).y = place x (k.pos true) := k.on_right x
  rw [p,q]
  rfl

theorem Uses.empty_mix (u : P.Uses D R ω l x) (a : P.Wide) (h : k.inside R)
    (ι : Fin 3) : P.mix (P.emptyTicket ι k) ω = 0 := by
  refine Eq.trans (P.mix_eq (g := fun _ =>
    toll (sample P.setup x.1) (direction ι) 0 0 0 (k.idAt x)) fun y e j => ?_) (P.mix_const _ ω)
  have t := (k.seen (u.see e) h (by have := u.large; omega)).1
  unfold emptyTicket
  have v : Thin (sample P.setup x.1) x.1.2.1 P.setup.p :=
    ⟨u.2.1.1.2,rfl,(a ω).2.2.2.2.2.2.2.2.1,(a ω).2.2.2.2.2.2.2.2.2.1⟩
  by_cases b : k.bit x = true
  · rw [blank_eval (sample_thin (a y) (u.1 y j).1.1) ι (t.symm.trans b),blank_eval v ι b]
    simp only [← k.fee_pair u.2.1 (u.1 y j).1 (u.see e) (u.room j) h b ι]
  exact (idle_toll _ _ _ _ (sample_thin (a y) (u.1 y j).1.1)
    (mt (t.trans ·) b)).trans (idle_toll _ _ _ _ v b).symm
end Panel
end Gap.Sync

end PD3
