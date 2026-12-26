module

public import PD3.MatchFold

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

def target (P : Panel Ω s m) (α : Fin 3) (z : Vec) (ω : Ω) :=
  guide P.setup (P.src ω).2.1 (moveRoot z (P.src ω).2.2) (P.render α ω (P.src ω).2.2)

def reachBox (A : Setup) (M K : ℕ) := M + radius A K + 1

theorem empty_move (u : P.Uses D R ω l x) (e : Close (B/2) 0 z)
    (s₀ : B+1 ≤ R) (m₀ : 2*M ≤ B) :
    emptyAt M (moveRoot z x) := by
  intro y h
  have t := h.translate z
  rw [zero_add] at t
  simpa only [moveRoot,place,at_add] using u.2.1.2.2 _ (e.extend t (by omega))

theorem deviation (h : P.Uses D R ω (P.src ω).2.1 (P.src ω).2.2)
    (a : Ready P.setup (P.src ω).2.1) (e : Close (B/2) 0 z)
    (s₀ : B+1 ≤ R) (m₀ : 2*reachBox P.setup M K ≤ B)
    (q : Neighbors M (short P.setup (P.src ω).2.1 K) (moveRoot z (P.src ω).2.2))
    (α : Fin 3) (t : Close M z v) (i : Indices 3 (P.src ω).1 s m)
    (g : (i,place (P.src ω).2.2 v) ∉ (sample P.setup (P.src ω).2.2.1).unmarked) :
    let x := (P.src ω).2.2
    |P.render α ω x (i,place x v) - P.target α z ω| ≤
      P.subtotal α B (reachBox P.setup M K) z ω / P.setup.p := by
  intro x
  have w := h.2.1.1
  have p := sample_thin a w
  refine P.contracted α B _ z ω p.positive p.half _ _ ?_
  intro f F
  unfold reachBox at m₀ F
  have d : Close M 0 (v-z) := by
    intro i
    simpa only [Pi.zero_apply,Pi.sub_apply,zero_sub,abs_neg] using t.symm i
  have y : place (moveRoot z x) (v-z) = place x v := by
    simp only [place,moveRoot,at_add,sub_add_cancel]
  have u := constant_box (x := moveRoot z x) (i := i) a w q
    (empty_move h e s₀ (by omega)) (F.support h e s₀ m₀) d (by rw [y]; exact g)
  rw [y] at u
  exact u

end Panel
end Gap.Sync

end PD3
