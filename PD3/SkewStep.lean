module

public import PD3.BlendApprox
public import PD3.SkewReversal
public import PD3.CoarseVariance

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

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

open Panel ProbabilityTheory
variable {P : Finset (Point 3 n)} {K : ℝ} {Q : ℕ}

def fieldSum (n : ℕ) (s : ℝ) (m : ℕ) :=
  GateCharge.spatial (table n s m).circuit slant

def heap (s : ℝ) (m : ℕ) (w : Indices 3 n s m → Bool) :=
  PeriodFlow.block (table n s m) w (Current.row (table n s m).circuit.wiring
      (fieldSum n s m) w)

def stepSum (n : ℕ) (w : List Bond3) (x : Point 3 n) :=
  (wordLift n w x.val 0 : ℝ) + (wordLift n w x.val 1 : ℝ)

theorem heap_add (s : ℝ) (m : ℕ) (w : Indices 3 n s m → Bool) :
    heap s m w = fun x => PeriodFlow.block (table n s m) w
        (Current.row (table n s m).circuit.wiring (chargeAt n s m 0) w) x +
      PeriodFlow.block (table n s m) w
        (Current.row (table n s m).circuit.wiring (chargeAt n s m 1) w) x := by
  funext x
  simp only [heap,PeriodFlow.block,Current.row,fieldSum,chargeAt,slant,spatial_add,
    sum_add_distrib]

theorem heap_eq (s : ℝ) (m : ℕ) (w : Indices 3 n s m → Bool) :
    heap s m w = stepSum n (concatenate s (approx s (bonds 3 n) m w)) := by
  rw [heap_add,block_lift,block_lift]
  rfl

def tiltedNet (s : ℝ) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) := netValue (turn (table n s m) w) P (heap s m w)

def tiltedArcs (s : ℝ) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) := arcSquares (turn (table n s m) w) P (heap s m w)

def netWord (P : Finset (Point 3 n)) (w : List Bond3) :=
  netValue (restrictBox n (Period.transact (endpoint n) w)) P (stepSum n w)

def arcWord (P : Finset (Point 3 n)) (w : List Bond3) :=
  arcSquares (restrictBox n (Period.transact (endpoint n) w)) P (stepSum n w)

theorem net_trial (s : ℝ) (P : Finset (Point 3 n)) (m : ℕ) (w : Indices 3 n s m → Bool) :
    netWord P (concatenate s (approx s (bonds 3 n) m w)) = tiltedNet s P m w := by
  rw [tiltedNet,heap_eq,netWord,restriction (σ := turn (table n s m) w)
    (f := Period.transact (endpoint n) (concatenate s (approx s (bonds 3 n) m w)))
    (enact 3 n s m (by decide) w)]

theorem arcs_trial (s : ℝ) (P : Finset (Point 3 n)) (m : ℕ) (w : Indices 3 n s m → Bool) :
    arcWord P (concatenate s (approx s (bonds 3 n) m w)) = tiltedArcs s P m w := by
  rw [tiltedArcs,heap_eq,arcWord,restriction (σ := turn (table n s m) w)
    (f := Period.transact (endpoint n) (concatenate s (approx s (bonds 3 n) m w)))
    (enact 3 n s m (by decide) w)]

theorem net_normalize (s : ℝ) (P : Finset (Point 3 n)) (ω : Ω) :
    netWord P (history s n ω) / V n = Coarse.unpaid s n true P ω := by
  change _ = (∑ x ∈ dead (physical s n ω) P, (Pin.stepAt s n ω 0 x + Pin.stepAt s n ω 1 x))^2
  simp only [netWord,stepSum,netValue,Pin.stepAt,← add_div,← sum_div,div_pow,
    Real.sq_sqrt (V_pos n).le,physical,box_word]
  rfl

theorem arcs_normalize (s : ℝ) (P : Finset (Point 3 n)) (ω : Ω) :
    arcWord P (history s n ω) / V n = Pin.skew s n P 0 1 ω := by
  simp only [arcWord,Pin.skew,arcSquares,tailFlow,stepSum,Pi.add_apply,Pin.stepAt,
    ← add_div,← sum_div,div_pow,Real.sq_sqrt (V_pos n).le,physical,box_word]
  rfl

def slantZ (o : draw n s m) := tiltedArcs s o.1 m o.2.2 / V n
def slantH (ρ : ℝ) (o : draw n s m) := ρ * tiltedNet s o.1 m o.2.2

end Price
end Gap.Sync

end PD3
