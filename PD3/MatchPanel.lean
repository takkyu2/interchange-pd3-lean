module

public import PD3.MatchCharge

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

abbrev Source (s : ℝ) (m : ℕ) := Σ j : ℕ, List (Indices 3 j s m) × Root j s m

structure Panel (Ω : Type) [Fintype Ω] (s : ℝ) (m : ℕ) where
  prob : Law Ω
  src : Ω → Source s m
  keep : Ω → Prop
  tag : Ω → ℝ
  width : ℕ
  setup : Setup

namespace Panel
variable {Ω : Type} [Fintype Ω] (P : Panel Ω s m) {ω : Ω} {k : Key s m}

def window (ω : Ω) := view moveRoot lamps P.width (P.src ω).2.2

def mix (f : Ω → ℝ) := filtered P.prob P.window P.keep P.tag f

def recorded (α : Fin 3) (z : Vec) (j : ℕ) (ω : Ω) :=
  signal P.setup (P.src ω).2.1 α (P.src ω).2.2 z j

def changeAt (α : Fin 3) (k : Key s m) (r b : Bool) (ω : Ω) :=
  k.delta P.setup α (P.src ω).2.2 r b

def charge (α : Fin 3) (k : Key s m) (r b : Bool) (ω : Ω) :=
  k.fee P.setup α (P.src ω).2.2 r b

def project (α : Fin 3) (ω : Ω) (x : Root n s m) (z : Vec) (i : Indices 3 n s m) :=
  P.mix (P.recorded α z (index x z i)) ω

def Fits (D : Depth) (R : ℕ) :=
  ∀ y, P.keep y → Sound P.setup (P.src y).2.1 D R (P.src y).2.2 ∧
    2*P.width < side (P.src y).1

def Uses (D : Depth) (R : ℕ) (ω : Ω) (l : List (Indices 3 n s m)) (x : Root n s m) :=
  (P.Fits D R) ∧ Sound P.setup l D R x ∧ D.span R ≤ P.width ∧ D.step+1 ≤ P.width ∧
    2*P.width < side n ∧ view moveRoot lamps P.width x = P.window ω

theorem mix_eq {f g : Ω → ℝ}
    (h : ∀ y, P.window y = P.window ω → P.keep y → f y = g y) :
    P.mix f ω = P.mix g ω :=
  filtered_eq _ _ _ _ fun y _ => h y

theorem mix_const (c : ℝ) (ω : Ω) : P.mix (fun _ => c) ω = 0 := filtered_zero ..

theorem mix_mean (μ : Law Bool) (f : Bool → Ω → ℝ) (ω : Ω) :
    μ.E (fun b => P.mix (f b) ω) = P.mix (fun y => μ.E fun b => f b y) ω := by
  simp only [mix,Law.E,Fintype.sum_bool,filtered_add,filtered_mul]

variable {P}
theorem Uses.room (u : P.Uses D R ω l x) {y : Ω} (v : P.keep y) :
    Room D R P.width n (P.src y).1 :=
  ⟨u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,(u.1 y v).2⟩

theorem Uses.large (u : P.Uses D R ω l x) : R+1 ≤ P.width := by
  have h := u.2.2.1
  unfold Depth.span at h
  omega

theorem Uses.see (u : P.Uses D R ω l x) {y : Ω} (e : P.window y = P.window ω) :
    See P.width x (P.src y).2.2 := u.2.2.2.2.2.trans e.symm

theorem Uses.quiet (u : P.Uses D R ω l x) (h : Close R 0 z) (α : Fin 3)
    (v : touchAt x z i ≠ true) :
    P.project α ω x z i = P.project α ω x z ((table n s m).circuit.next i) :=
  P.mix_eq fun y e a => index_idle u.2.1 (u.1 y a).1 (u.see e) u.large h α v

theorem Uses.gradient (u : P.Uses D R ω l x) (h : k.inside R)
    (v : k.bit x = true) (α : Fin 3) (r b : Bool) :
    P.project α ω x (k.landing P.setup x r b) ((table n s m).circuit.next (k.idAt x)) -
      P.project α ω x (k.pos r) (k.idAt x) =
      P.mix (P.changeAt α k r b) ω := by
  unfold Panel.project mix
  rw [← filtered_sub]
  exact P.mix_eq fun y e a => k.delta_pair u.2.1 (u.1 y a).1 (u.see e) (u.room a) h v α r b
end Panel

namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}
theorem Uses.fee_zero (u : P.Uses D R ω l x) (h : k.inside R)
    (v : k.bit x = true) (α : Fin 3) (r b : Bool) :
    P.mix (P.charge α k r b) ω = 0 :=
  Eq.trans (P.mix_eq fun y e a =>
    (k.fee_pair u.2.1 (u.1 y a).1 (u.see e) (u.room a) h v α r b).symm) (P.mix_const _ ω)

theorem Uses.harmonic (u : P.Uses D R ω l x) (h : k.inside R)
    (v : k.bit x = true) (α : Fin 3) (r : Bool) :
    (Law.coin P.setup.p).E (fun b => P.mix (P.changeAt α k r b) ω) = 0 := by
  let f (b : Bool) (y : Ω) := P.charge α k r b y + P.changeAt α k r b y
  have z (b : Bool) : P.mix (f b) ω = P.mix (P.changeAt α k r b) ω := by
    unfold f
    rw [mix,filtered_add]
    exact (congrArg (· + _) (u.fee_zero h v α r b)).trans (zero_add _)
  simp_rw [← z]
  rw [P.mix_mean]
  refine (P.mix_eq ?_).trans (P.mix_const 0 ω)
  intro y e a
  have w := (k.seen (u.see e) h (by have := u.large;omega)).1.symm.trans v
  exact k.law (u.1 y a).1 h w α r

theorem Uses.dead_zero (u : P.Uses D R ω l x) (h : k.inside R)
    (v : k.bit x = true) (α : Fin 3) (r b : Bool)
    (d : k.start x r ∈ (sample P.setup x.1).unmarked) :
    P.mix (P.changeAt α k r b) ω = 0 := by
  refine (P.mix_eq ?_).trans (P.mix_const 0 ω)
  intro y e a
  obtain ⟨g,_⟩ := u.1 y a
  have m := (k.agreement u.2.1 g (u.see e) (u.room a) h v r).mp d
  unfold changeAt
  rw [k.delta_eq P.setup (P.src y).2.1]
  unfold adjusted Key.finish branch
  let G := Pool.sample P.setup (P.src y).2.2.1
  have V : G.Active := g.1.2
  rw [relative_dead G _ V _ m,relative_dead G _ V _ (G.bare_closed (fun _ => b) m),sub_zero]
end Panel

end Gap.Sync

end PD3
