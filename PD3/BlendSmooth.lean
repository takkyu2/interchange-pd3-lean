module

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

open Wind CurrentBand
variable {h : ℕ} {β σ δ ε : ℝ} {ok : Both n t s m → Prop}
set_option synthInstance.maxSize 1024

open Canopy

def blendAt (A : Setup) (l : List (Indices 3 n s m)) (c : Bool) (ι α : Fin 3)
    (h : ℕ) (z : Vec) (x : Root n s m) :=
  (lens h).E fun i => if c then
    dualScore A l ι α (Pool.anchor A l α (moveRoot z x)) (moveRoot (shiftBy z i) x)
    else blankScore A l ι (moveRoot (shiftBy z i) x)

def principal (A : Setup) (l : List (Indices 3 n s m)) (ι : Fin 3) (o : draw n s m) :=
  if Pool.usable A l o then freshEnergy (sample A o).bare (sample A o).p
    ((sample A o).bias (direction ι)) else 0

theorem blank_total (A : Setup) (l : List (Indices 3 n s m)) (ι : Fin 3) (o : draw n s m) :
    (∑ x, blankScore A l ι (o,x)) = principal A l ι o := by
  by_cases v : Pool.usable A l o
  · have w : played (sample A o) (direction ι) 0 = 0 := by simp [played]
    simp only [blankScore,principal,ite_eq_left v]
    rw [pin_sum,toll_sum _ _ _ _ w]
    simp [destination,Law.const]
  simp [blankScore,principal,v]

theorem principal_total (A : Setup) (l : List (Indices 3 n s m)) (ι α : Fin 3)
    (h : ℕ) (z : Vec) (o : draw n s m) :
    (∑ x, blendAt A l false ι α h z (o,x)) = principal A l ι o := by
  simp only [blendAt,Bool.false_eq_true,↓reduceIte,← Law.sum]
  refine Eq.trans ?_ (blank_total A l ι o)
  refine Eq.trans ?_ ((lens h).const _)
  exact Law.congr _ fun i => at_sum (shiftBy z i) (fun y => blankScore A l ι (o,y))

theorem dual_center (A : Setup) (l : List (Indices 3 n s m)) (ι α : Fin 3)
    (h : ℕ) (z : Vec) (x : Root n s m) :
    blendAt A l true ι α h z x =
      (lens h).E (fun i => dualScore A l ι α 0 (moveRoot (shiftBy z i) x)) +
      2 * smoothedFlow A l ι h z x * Pool.anchor A l α (moveRoot z x) := by
  simp only [blendAt,↓reduceIte,smoothedFlow]
  rw [← Law.const_mul,← Law.mul_const,← Law.add]
  exact Law.congr _ fun i => by rw [dualScore_change _ _ _ _ _ 0,sub_zero]

def dualError (A : Setup) (l : List (Indices 3 n s m)) (ι α : Fin 3)
    (h : ℕ) (o : draw n s m) :=
  ∑ y, liveFlow A l ι (o,y) * double h (fun w => Pool.anchor A l α (o,w)) y

theorem dual_total (a : Ready A l) (ι α : Fin 3) (b : spanAt h < side n)
    (z : Vec) (o : draw n s m) :
    (∑ x, blendAt A l true ι α h z (o,x)) =
      dualIncome A l ι α o +
      2 * dualError A l ι α h o := by
  simp only [dual_center,sum_add_distrib,← Law.sum]
  congr 1
  · refine Eq.trans ?_ (dualScore_sum a ι α o)
    refine Eq.trans ?_ ((lens h).const _)
    exact Law.congr _ fun i => at_sum (shiftBy z i) (fun y => dualScore A l ι α 0 (o,y))
  simp only [center_flow A l ι b,mul_assoc,← mul_sum]
  refine congrArg ((2:ℝ) * ·) ((at_sum z (fun x =>
    double h (fun y => liveFlow A l ι (o,y)) x * Pool.anchor A l α (o,x))).trans ?_)
  exact transport _ _ _
end Panel
end Gap.Sync

end PD3
