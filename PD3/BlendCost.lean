module

public import PD3.BlendFix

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

open Wind CurrentBand
variable {h : ℕ} {β σ δ ε : ℝ} {ok : Both n t s m → Prop}
set_option synthInstance.maxSize 1024
theorem dual_site (a : Ready A l) (ι α : Fin 3) (x : Root n s m) (h : Close R z v)
    (w : Pool.usable A l x.1) (i : Button s m) (y : Point 3 n)
    (e : ((sample A x.1).C.edge (pinAt (place x v) i)).Touch y)
    (g : (pinAt (place x v) i,y) ∉ (sample A x.1).unmarked) :
    |electric A α x.1 (pinAt (place x v) i,y) - Pool.anchor A l α (moveRoot z x) -
      dualShift A l ι α x.1 (pinAt (place x v) i,y)| ≤
        (R+2) * fieldSum A l α z (R+1) x := by
  obtain ⟨u,d,rfl⟩ := near_site (x := x) (v := v) (i := i) e
  let j := (pinAt (place x v) i,place x u)
  have b : |electric A α x.1 j - Pool.anchor A l α (moveRoot v x) - dualShift A l ι α x.1 j| ≤
      fieldSum A l α z (R+1) x := by
    refine (((dualShift_spec a w ι α).2 j g).2 (place x v) (at_dist x.2 d.symm)).trans ?_
    exact single_le_sum (f := fun p => distance A l α (moveRoot p x))
      (fun _ _ => distance_nn ..) (in_cube.mpr (h.tri d))
  have c := fieldSum_le a α x (h.mono (Nat.le_succ _))
  rw [show electric A α x.1 j - Pool.anchor A l α (moveRoot z x) - dualShift A l ι α x.1 j =
    (electric A α x.1 j - Pool.anchor A l α (moveRoot v x) - dualShift A l ι α x.1 j) +
    (Pool.anchor A l α (moveRoot v x) - Pool.anchor A l α (moveRoot z x)) by ring]
  refine (abs_add_le ..).trans ((add_le_add b c).trans_eq ?_)
  push_cast
  ring

theorem dual_window (a : Ready A l) (ι α : Fin 3) (x : Root n s m) (h : Close R z v)
    {δ : ℝ} (q : 0 < δ) :
    |dualScore A l ι α (Pool.anchor A l α (moveRoot z x)) (moveRoot v x)| ≤
      loadAt x v * (2+3/δ+4*((R+2)*fieldSum A l α z (R+1) x)) +
        δ * siteHeat A l α (moveRoot v x) := by
  have nn := fieldSum_nn A l α z (R+1) x
  have wn : 0 ≤ loadAt x v := zero_le_one.trans (one_weight ..)
  by_cases w : Pool.usable A l x.1
  · have e := sample_thin a w
    unfold dualScore siteHeat
    have hw : Pool.usable A l (moveRoot v x).1 := w
    rw [ite_eq_left hw,ite_eq_left hw,mul_sum]
    refine active_sum (moveRoot v x) _ _ (by positivity)
      (fun _ => mul_nonneg q.le (gateBill_nn ..))
      (fun i d => idle_toll _ _ _ _ e d) (fun i => ?_)
    exact toll_cost _ _ _ _ e q (dir_bound ι) (by positivity) (dual_site a ι α x h w i)
  have b := siteHeat_nn A l α (moveRoot v x)
  have hw : ¬Pool.usable A l (moveRoot v x).1 := w
  rw [dualScore,ite_eq_right hw,abs_zero]
  positivity

theorem blank_gate {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    {U : Probe I X} {h : I → Bool} {i : I} {f : I → ℝ}
    (v : Thin U h p) (c : ∀ j, |f j| ≤ 1) :
    |toll U f 0 0 0 i| ≤ 2 := by
  have t (y) : |earned U f 0 0 0 (i,y)| ≤ 1 := by
    simp only [earned,Pi.zero_apply,sub_zero,mul_zero,add_zero]
    refine (Resol.abs_average _ _).trans ?_
    refine ((U.p i).mono fun x => ?_).trans_eq ((U.p i).const 1)
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (bias_le _ _ c _ _)
  rw [toll_pair U f 0 0 v,Probe.Layout.jumpAt]
  simp only [Pi.zero_apply,sub_zero,mul_zero,add_zero]
  exact (abs_add_le ..).trans ((add_le_add (t _) (t _)).trans_eq (by norm_num))

def blankScore (A : Setup) (l : List (Indices 3 n s m)) (d : Fin 3) (x : Root n s m) :=
  if Pool.usable A l x.1 then ∑ i, toll (sample A x.1) (direction d) 0 0 0 (pinAt x.2 i)
  else 0

theorem blank_bound (a : Ready A l) (d : Fin 3) (x : Root n s m) (v : Vec) :
    |blankScore A l d (moveRoot v x)| ≤ loadAt x v * 2 := by
  by_cases w : Pool.usable A l (moveRoot v x).1
  · rw [blankScore,ite_eq_left w]
    have e := sample_thin a w
    refine le_trans (b := loadAt x v * 2 + ∑ _ : Button s m, (0:ℝ)) ?_ (by simp)
    refine active_sum (moveRoot v x) _ (fun _ => 0) zero_le_two (fun _ => le_rfl)
      (fun _ b => idle_toll _ _ _ _ e b) (fun i => ?_)
    rw [add_zero]
    exact blank_gate e (dir_bound d)
  rw [blankScore,ite_eq_right w,abs_zero]
  exact mul_nonneg (zero_le_one.trans (one_weight ..)) zero_le_two

end Panel
end Gap.Sync

end PD3
