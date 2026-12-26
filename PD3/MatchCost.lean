module

public import PD3.MatchHeat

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

theorem near_site {i : Button s m} {y : Point 3 n}
    (e : ((table n s m).edge (pinAt (place x v) i)).Touch y) :
    ∃ u, Close 1 v u ∧ y = place x u := by
  rcases e with q|q
  · exact ⟨v,Close.refl _ _,q⟩
  exact ⟨_,step_close v i.2.1,q.trans (gate_right x (i.1,i.2.2) v i.2.1)⟩

theorem charged_site (a : Ready A l) (α : Fin 3) (x : Root n s m) (h : Close R z v)
    (w : Pool.usable A l x.1) (i : Button s m) (y : Point 3 n)
    (e : ((sample A x.1).C.edge (pinAt (place x v) i)).Touch y)
    (g : (pinAt (place x v) i,y) ∉ (sample A x.1).unmarked) :
    |electric A α x.1 (pinAt (place x v) i,y) - Pool.anchor A l α (moveRoot z x) -
      shift A l α x.1 (pinAt (place x v) i,y)| ≤
        (R+2) * fieldSum A l α z (R+1) x := by
  obtain ⟨u,d,rfl⟩ := near_site (x := x) (v := v) (i := i) e
  let j := (pinAt (place x v) i,place x u)
  have b : |electric A α x.1 j - Pool.anchor A l α (moveRoot v x) - shift A l α x.1 j| ≤
      fieldSum A l α z (R+1) x := by
    refine (((shift_spec a w α).2 j g).2 (place x v) (at_dist x.2 d.symm)).trans ?_
    exact single_le_sum (f := fun p => distance A l α (moveRoot p x))
      (fun _ _ => distance_nn ..) (in_cube.mpr (h.tri d))
  have c := fieldSum_le a α x (h.mono (Nat.le_succ _))
  rw [show electric A α x.1 j - Pool.anchor A l α (moveRoot z x) - shift A l α x.1 j =
    (electric A α x.1 j - Pool.anchor A l α (moveRoot v x) - shift A l α x.1 j) +
    (Pool.anchor A l α (moveRoot v x) - Pool.anchor A l α (moveRoot z x)) by ring]
  refine (abs_add_le ..).trans ((add_le_add b c).trans_eq ?_)
  push_cast
  ring

theorem score_window (a : Ready A l) (α : Fin 3) (x : Root n s m) (h : Close R z v)
    {δ : ℝ} (q : 0 < δ) :
    |score A l α (Pool.anchor A l α (moveRoot z x)) (moveRoot v x)| ≤
      loadAt x v * (2+3/δ+4*((R+2)*fieldSum A l α z (R+1) x)) +
        δ * siteHeat A l α (moveRoot v x) := by
  have nn := fieldSum_nn A l α z (R+1) x
  have wn : 0 ≤ loadAt x v := zero_le_one.trans (one_weight ..)
  by_cases w : Pool.usable A l x.1
  · have e := sample_thin a w
    unfold score siteHeat
    have hw : Pool.usable A l (moveRoot v x).1 := w
    rw [ite_eq_left hw,ite_eq_left hw,mul_sum]
    refine active_sum (moveRoot v x) _ _ (by positivity)
      (fun _ => mul_nonneg q.le (gateBill_nn ..))
      (fun i d => idle_toll _ _ _ _ e d) (fun i => ?_)
    exact toll_cost _ _ _ _ e q (dir_bound α) (by positivity) (charged_site a α x h w i)
  have b := siteHeat_nn A l α (moveRoot v x)
  have hw : ¬Pool.usable A l (moveRoot v x).1 := w
  rw [score,ite_eq_right hw,abs_zero]
  positivity

end Panel
end Gap.Sync

end PD3
