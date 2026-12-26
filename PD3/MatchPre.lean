module

public import PD3.MatchAccess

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

def spreadAt (P : Panel Ω s m) (α : Fin 3) (z : Vec) (ω : Ω) :=
  let X := P.src ω
  distance P.setup X.2.1 α (moveRoot z X.2.2)

def slopeAt (P : Panel Ω s m) (α : Fin 3) (z : Vec) (ω : Ω) :=
  let X := P.src ω
  anchor P.setup X.2.1 α (moveRoot z X.2.2) - anchor P.setup X.2.1 α X.2.2

def ceiling (P : Panel Ω s m) (α : Fin 3) (z : Vec) (ω : Ω) :=
  |P.mix (P.slopeAt α z) ω| + 2 * avg P.prob P.window (P.spreadAt α z) ω

def Near (P : Panel Ω s m) (R : ℕ) :=
  ∀ ω, P.keep ω → Neighbors R (Adherent P.setup (P.src ω).2.1) (P.src ω).2.2

theorem avg_nonneg (P : Panel Ω s m) {f : Ω → ℝ} (p : ∀ x, 0 ≤ f x) (ω : Ω) :
    0 ≤ avg P.prob P.window f ω :=
  div_nonneg (P.prob.nonneg_E fun x => mul_nonneg (ind_mem _).1 (p x))
    (P.prob.prob_mem _).1

theorem ceiling_nn (P : Panel Ω s m) (α : Fin 3) (z : Vec) (ω : Ω) :
    0 ≤ P.ceiling α z ω :=
  add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (P.avg_nonneg (fun _ => distance_nn ..) ω))

theorem mix_control (P : Panel Ω s m) (u : P.Bounded) {f g h : Ω → ℝ}
    (p : ∀ y, 0 ≤ h y)
    (e : ∀ y, P.window y = P.window ω → P.keep y → |f y - g y| ≤ h y) :
    |P.mix f ω| ≤ |P.mix g ω| + 2 * avg P.prob P.window h ω := by
  have k := abs_add_le (P.mix g ω) (P.mix f ω - P.mix g ω)
  rw [add_sub_cancel] at k
  refine k.trans (add_le_add le_rfl ?_)
  unfold mix
  rw [← filtered_sub]
  refine (avg_abs _ _ _ _).trans ?_
  rw [Pool.avg,Pool.avg,← Law.cond_mul]
  refine avg_mono _ _ _ fun y v t => ?_
  by_cases m : P.keep y
  · rw [abs_mul]
    exact mul_le_mul (balance_le _ _ _ u v) (e y t m) (abs_nonneg _) zero_le_two
  rw [balance_out _ _ _ m,zero_mul,abs_zero]
  exact mul_nonneg zero_le_two (p _)

theorem pre_le (h : P.ClearFor D R) (q : P.Near R) (g : P.keep ω)
    (α : Fin 3) (j : Label B s m) (b : B+1 ≤ R) (a : P.focus j ω) :
    |P.pre α j ω| ≤ P.ceiling α ((mark j).pos j.2) ω := by
  let x := (P.src ω).2.2
  let k := mark j
  let r := j.2
  have w := P.focus_source D R h g
  have t : k.inside R := fun z => (mark_inside j z).mono b
  have v : k.bit x = true := a
  change |P.render α ω x (k.idAt x,place x (k.pos r))| ≤ _
  rw [w.imprint (t r)]
  split
  · rw [abs_zero]; exact ceiling_nn ..
  next live =>
    refine P.mix_control h.2.2.2 (fun _ => distance_nn ..) ?_
    intro y e m
    let Y := P.src y
    have u := (h.1 y m).1
    have d := w.see e
    have l : k.start Y.2.2 r ∉ (sample P.setup Y.2.2.1).unmarked :=
      mt (k.agreement w.2.1 u d (w.room m) t v r).mpr live
    have o := (k.seen d t (Nat.le_of_succ_le w.large)).1.symm.trans v
    have f := index_read w.2.1 u d w.large (t r) α
      ((k.id_time x).trans (k.id_time Y.2.2).symm) v o
    unfold recorded
    rw [f]
    change |(electric P.setup α Y.2.2.1 (k.start Y.2.2 r) -
      (if k.start Y.2.2 r ∈ (sample P.setup Y.2.2.1).unmarked then 0 else
        Pool.anchor P.setup Y.2.1 α Y.2.2)) - (Pool.anchor P.setup Y.2.1 α (moveRoot (k.pos r) Y.2.2) -
        Pool.anchor P.setup Y.2.1 α Y.2.2)| ≤ _
    rw [ite_eq_right l,sub_sub_sub_cancel_right]
    exact (q y m _ (t r) u.1 _ l).2 α

end Panel
end Gap.Sync

end PD3
