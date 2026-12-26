module

public import PD3.MatchCost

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

variable {β σ δ ε : ℝ} {ok : Both n t s m → Prop}

theorem root_heat (a : Funded A β ρ l) (α : Fin 3) (v : Vec) :
    (rooted (lot n s ρ A.p m)).E (fun x => siteHeat A l α (moveRoot v x)) ≤
      (2 + 4/A.p) * (4 * β) := by
  rw [(root_fixed _).1 v (siteHeat A l α),root_mean,div_le_iff₀ (V_pos n)]
  refine (Law.mono _ (siteHeat_sum a.1 α)).trans ?_
  rw [Law.const_mul,Law.const_mul]
  have hp := a.1.2.2.2.2.2.2.2.2.1
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (a.2.2.2.2.2.2.2.1 α) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : 0 ≤ 2 + 4/A.p)).trans_eq ?_
  ring

theorem root_reserve (a : Funded A β ρ l) (α : Fin 3) (f : Root n s m → ℝ) (d : 0 < δ) :
    let μ := rooted (lot n s ρ A.p m)
    μ.E (fun x => max 0 (|f x * distance A l α x| - 1/δ^7)) ≤
      δ * (β + μ.E fun x => f x ^ 8) := by
  dsimp only
  rw [root_mean,root_mean,div_le_iff₀ (V_pos n)]
  refine (Law.mono _ fun o => guard_cut a.1 α o (fun y => f (o,y)) d).trans ?_
  rw [Law.const_mul,Law.add]
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (a.2.2.2.2.2.2.2.2 α) _) d.le).trans_eq ?_
  have := V_pos n
  field_simp

theorem moved_reserve (a : Funded A β ρ l) (α : Fin 3) (f : Root n s m → ℝ) (d : 0 < δ)
    (v : Vec) :
    let μ := rooted (lot n s ρ A.p m)
    μ.E (fun x => max 0 (|f x * distance A l α (moveRoot v x)| - 1/δ^7)) ≤
      δ * (β + μ.E fun x => f x ^ 8) := by
  let μ := lot n s ρ A.p m
  have e := root_reserve a α (fun x => f (moveRoot (-v) x)) d
  dsimp only at e
  rw [← (root_fixed μ).1 v,← (root_fixed μ).1 v (fun x => f (moveRoot (-v) x)^8)] at e
  have y (x : Root n s m) : moveRoot (-v) (moveRoot v x) = x := by
    simp [moveRoot,at_add,at_zero]
  simpa only [y] using e

def passage (P : Panel Ω s m) (α : Fin 3) (z : Vec) (ω : Ω) :=
  distance P.setup (P.src ω).2.1 α (moveRoot z (P.src ω).2.2)

def anchoredFee (P : Panel Ω s m) (α : Fin 3) (z v : Vec) (ω : Ω) :=
  score P.setup (P.src ω).2.1 α (Pool.anchor P.setup (P.src ω).2.1 α
    (moveRoot z (P.src ω).2.2)) (moveRoot v (P.src ω).2.2)

def heat (P : Panel Ω s m) (α : Fin 3) (z : Vec) (ω : Ω) :=
  siteHeat P.setup (P.src ω).2.1 α (moveRoot z (P.src ω).2.2)

theorem team_heat (a : Funded A β ρ l) (b : Funded A β σ L) (ok : Both n t s m → Prop)
    (H : ℕ) (α : Fin 3) (v : Vec) :
    let P := team A ρ σ l L H ok
    P.prob.E (P.heat α v) ≤ (2 + 4/A.p) * (4 * β) := by
  dsimp only [heat,team,pooled]
  rw [half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (root_heat a α v) (root_heat b α v)).trans_eq (by ring)

theorem team_reserve (a : Funded A β ρ l) (b : Funded A β σ L) (ok : Both n t s m → Prop)
    (H : ℕ) (α : Fin 3) (f : Both n t s m → ℝ) (d : 0 < δ) (v : Vec) :
    let P := team A ρ σ l L H ok
    P.prob.E (fun x => max 0 (|f x * P.passage α v x| - 1/δ^7)) ≤
      δ * (β + P.prob.E fun x => f x ^ 8) := by
  dsimp only [passage,team,pooled]
  rw [half_E,half_E,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add (moved_reserve a α (fun x => f (.inl x)) d v)
    (moved_reserve b α (fun x => f (.inr x)) d v)).trans_eq ?_
  ring

end Panel
end Gap.Sync

end PD3
