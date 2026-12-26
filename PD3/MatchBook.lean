module

public import PD3.MatchExpense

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

theorem mix_plus (P : Panel Ω s m) (f g : Ω → ℝ) (ω : Ω) :
    P.mix (fun x => f x + g x) ω = P.mix f ω + P.mix g ω := filtered_add ..

theorem mix_minus (P : Panel Ω s m) (f g : Ω → ℝ) (ω : Ω) :
    P.mix (fun x => f x - g x) ω = P.mix f ω - P.mix g ω := filtered_sub ..

theorem mix_times (P : Panel Ω s m) (c : ℝ) (f : Ω → ℝ) (ω : Ω) :
    P.mix (fun x => c * f x) ω = c * P.mix f ω := filtered_mul ..

theorem mix_sum {ι : Type} (P : Panel Ω s m) (A : Finset ι) (f : ι → Ω → ℝ) (ω : Ω) :
    P.mix (fun x => ∑ i ∈ A, f i x) ω = ∑ i ∈ A, P.mix (f i) ω := by
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty,mix_const]
  | insert i A h ih => simp only [sum_insert h,mix_plus,ih]

def initial (P : Panel Ω s m) (α : Fin 3) (k : Key s m) (r : Bool) (y : Ω) :=
  let x := (P.src y).2.2
  electric P.setup α x.1 (k.start x r) - Pool.anchor P.setup (P.src y).2.1 α x

theorem Uses.initial_eq (u : P.Uses D R ω l x) (h : k.inside R)
    (v : k.bit x = true) (α : Fin 3) (r : Bool)
    (g : k.start x r ∉ (sample P.setup x.1).unmarked) :
    P.mix (P.initial α k r) ω = P.render α ω x (k.start x r) := by
  unfold Key.start at g
  rw [Key.start,u.imprint (h r),ite_eq_right g]
  refine P.mix_eq fun y e a => ?_
  have z := (u.1 y a).1
  have b := (k.seen (u.see e) h (by have := u.large; omega)).1.symm.trans v
  have f := mt (k.agreement u.2.1 z (u.see e) (u.room a) h v r).mpr g
  have i := index_read u.2.1 z (u.see e) u.large (h r) α
    ((k.id_time x).trans (k.id_time (P.src y).2.2).symm) v b
  unfold recorded
  rw [i]
  unfold Key.start at f
  unfold value adjusted relative
  rw [ite_eq_right f]
  rfl

def proper (P : Panel Ω s m) (α : Fin 3) (k : Key s m) (r : Bool) (z : Vec) (y : Ω) :=
  let x := (P.src y).2.2
  electric P.setup α x.1 (k.start x r) -
    Pool.anchor P.setup (P.src y).2.1 α (moveRoot z x) -
    shift P.setup (P.src y).2.1 α x.1 (k.start x r)

theorem Uses.proper_eq (u : P.Uses D R ω l x) (a : P.Wide) (m : P.Near R)
    (h : k.inside R) (v : k.bit x = true) (α : Fin 3) (r : Bool) (z : Vec)
    (g : k.start x r ∉ (sample P.setup x.1).unmarked) :
    P.mix (P.proper α k r z) ω =
      P.render α ω x (k.start x r) - P.mix (P.slopeAt α z) ω := by
  rw [← u.initial_eq h v α r g,← mix_minus]
  refine P.mix_eq fun y e w => ?_
  have b := (u.1 y w).1
  have f := mt (k.agreement u.2.1 b (u.see e) (u.room w) h v r).mpr g
  have j := ((shift_spec (a y) b.1 α).2 _ f).1 (m y w _ (h r))
  dsimp only [proper,initial,slopeAt]
  rw [j]
  ring

theorem Uses.realized_pair (u : P.Uses D R ω l x) (h : k.inside R)
    (v : k.bit x = true) (α : Fin 3) (r : Bool) (y : Ω)
    (e : P.window y = P.window ω) (a : P.keep y) :
    realized (sample P.setup (P.src y).2.2.1) (direction α) (k.start (P.src y).2.2 r) =
      realized (sample P.setup x.1) (direction α) (k.start x r) := by
  change k.fee P.setup α (P.src y).2.2 r (k.trueBit (P.src y).2.2) =
    k.fee P.setup α x r (k.trueBit x)
  rw [← (k.seen (u.see e) h (by have := u.large; omega)).2]
  exact (k.fee_pair u.2.1 (u.1 y a).1 (u.see e) (u.room a) h v α r _).symm

end Panel
end Gap.Sync

end PD3
