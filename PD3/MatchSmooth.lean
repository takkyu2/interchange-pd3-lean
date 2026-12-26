module

public import PD3.MatchKernel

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

open Tent
variable {h : ℕ}

def double (h : ℕ) (f : Point 3 n → ℝ) :=
  Tent.convolve (tor n) (Tent.convolve (tor n) f (2^h)) (2^h)

theorem symmetric (f g : Point 3 n → ℝ) (M : ℕ) :
    (∑ x, Tent.convolve (tor n) f M x * g x) =
      ∑ x, f x * Tent.convolve (tor n) g M x := by
  simp only [Tent.convolve,div_mul_eq_mul_div,← mul_div_assoc,sum_mul,mul_sum,← sum_div]
  rw [sum_comm]
  refine congrArg (· / Tent.mass M) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  rw [Tent.peak,Tent.peak,(world n).symm x y]
  ring

theorem transport (f g : Point 3 n → ℝ) (h : ℕ) :
    (∑ x, double h f x * g x) = ∑ x, f x * double h g x := by
  unfold double
  rw [symmetric,symmetric]

def smoothed (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (h : ℕ) (z : Vec) (x : Root n s m) :=
  (lens h).E fun i => score A l α (Pool.anchor A l α (moveRoot z x)) (moveRoot (shiftBy z i) x)

def smoothedFlow (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (h : ℕ) (z : Vec) (x : Root n s m) :=
  (lens h).E fun i => liveFlow A l α (moveRoot (shiftBy z i) x)

theorem center_flow (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (b : spanAt h < side n) (z : Vec) (x : Root n s m) :
    smoothedFlow A l α h z x =
      double h (fun y => liveFlow A l α (x.1,y)) (place x z) :=
  lens_eval x.2 z b (fun y => liveFlow A l α (x.1,y))

theorem center_cost (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (h : ℕ) (z : Vec) (x : Root n s m) :
    smoothed A l α h z x =
      (lens h).E (fun i => score A l α 0 (moveRoot (shiftBy z i) x)) +
      2 * smoothedFlow A l α h z x * Pool.anchor A l α (moveRoot z x) := by
  unfold smoothed smoothedFlow
  rw [← Law.const_mul,← Law.mul_const,← Law.add]
  exact Law.congr _ fun i => by rw [score_change _ _ _ _ 0,sub_zero]

theorem at_sum (z : Vec) (f : Point 3 n → ℝ) :
    (∑ x, f (atPos z x)) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.ofBijective _ (at_bij n z)) f

def smoothError (A : Setup) (l : List (Indices 3 n s m)) (α : Fin 3)
    (h : ℕ) (o : draw n s m) :=
  ∑ y, liveFlow A l α (o,y) * double h (fun w => Pool.anchor A l α (o,w)) y

theorem smoothed_total (a : Ready A l) (α : Fin 3) (b : spanAt h < side n)
    (z : Vec) (o : draw n s m) :
    (∑ x, smoothed A l α h z (o,x)) =
      (if Pool.usable A l o then referenceMean (table n s m) (direction α) A.p o else 0) +
      2 * smoothError A l α h o := by
  simp only [center_cost,sum_add_distrib,← Law.sum]
  congr 1
  · refine Eq.trans ?_ (score_sum a α o)
    refine Eq.trans ?_ ((lens h).const _)
    exact Law.congr _ fun i => at_sum (shiftBy z i) (fun y => score A l α 0 (o,y))
  simp only [center_flow A l α b,mul_assoc,← mul_sum]
  refine congrArg ((2:ℝ) * ·) ((at_sum z (fun x =>
    double h (fun y => liveFlow A l α (o,y)) x * Pool.anchor A l α (o,x))).trans ?_)
  exact transport _ _ _

end Panel
end Gap.Sync

end PD3
