module

public import PD3.SkewStep
public import PD3.SkewScatter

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

theorem dead_add_le {X : Type} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X)
    (P : Finset X) (f g : X → ℝ) :
    cycleSquares σ P (f+g) ≤ 2*(cycleSquares σ P f + cycleSquares σ P g) := by
  simp only [cycleSquares,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun z _ => ?_
  simp only [Pi.add_apply,sum_add_distrib]
  linarith only [sq_nonneg ((∑ y ∈ z, f y) - ∑ y ∈ z, g y)]

theorem lost_eq (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) :
    trialLost s d P m w =
      cycleSquares (turn (table n s m) w) P (PeriodFlow.block (table n s m) w
        (Current.row (table n s m).circuit.wiring (chargeAt n s m d) w)) := by
  rw [trialLost,trialScatter,trialArcs,scatter,add_sub_cancel_right]

theorem lost_up (s : ℝ) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) :
    cycleSquares (turn (table n s m) w) P (heap s m w) ≤
    2 * (trialLost s 0 P m w + trialLost s 1 P m w) := by
  rw [heap_add,lost_eq,lost_eq]
  exact dead_add_le ..

theorem slant_sandwich (s : ℝ) (P : Finset (Point 3 n)) (m : ℕ)
    (Q : Indices 3 n s m → Law Bool) :
    (joint Q).E (refEnergy (table n s m).circuit.wiring Q
      (face (table n s m).circuit.first P) (fieldSum n s m)) ∈
    Set.Icc ((joint Q).E (tiltedArcs s P m))
      ((joint Q).E (tiltedArcs s P m) + 4*((joint Q).E (trialLost s 0 P m) +
        (joint Q).E (trialLost s 1 P m))) := by
  let S := table n s m
  let R := PeriodFlow.pins S P
  let F := fieldSum n s m
  let c := S.circuit.wiring
  have f : Conserved c F := GateCharge.conserved _ 0 _
  have a (w) : arcSum (c.perm w) R F = tiltedArcs s P m w := arc_project S w P F
  rw [← complete_identity Q R f]
  simp only [a]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) ((joint Q).nonneg_E fun w =>
      sum_nonneg fun Z _ => mul_nonneg (ind_mem _).1 (sq_nonneg _)))
  refine add_le_add le_rfl ?_
  rw [← Law.const_mul,← Law.add,← Law.const_mul]
  refine (joint Q).mono fun w => ?_
  have t : oneCost c R (Current.accessible c Q R) (fun _ _ => F) w ≤ deadSquares c R F w :=
    sum_le_sum fun Z _ => mul_le_of_le_one_left (sq_nonneg _) (ind_mem _).2
  exact (mul_le_mul_of_nonneg_left ((t.trans (cycle_down S w P F)).trans
    (lost_up s P m w)) zero_le_two).trans_eq (by ring)

theorem slant_lot (hs : 0 < s) (hq : 0 ≤ chance s m) (hp : 0 < p)
    (b : chance s m ≤ p) (c : p ≤ 1) (n : ℕ) (ρ : ℝ) :
    (lot n s ρ p m).E (referenceMean (table n s m) slant p) / V n ∈
    Set.Icc ((lot n s ρ p m).E slantZ)
      ((lot n s ρ p m).E slantZ + 4*(lostRate n s ρ 0 m + lostRate n s ρ 1 m)) := by
  rw [lostRate,lostRate,← Conduct.marginal hq hp b c (gates n s m) (equal_rate hs _ _)
    (ρ*V n) (fun o => trialLost s 0 o.1 m o.2),
    ← Conduct.marginal hq hp b c (gates n s m) (equal_rate hs _ _)
    (ρ*V n) (fun o => trialLost s 1 o.1 m o.2)]
  unfold slantZ
  simp only [div_eq_mul_inv,Law.mul_const,← add_mul,← mul_assoc]
  have y := inv_nonneg.mpr (V_pos n).le
  simp only [lot,experiment,Law.pair_E,flags_E,← Law.const_mul,← Law.add]
  exact ⟨mul_le_mul_of_nonneg_right (Law.mono _ fun P => Law.mono _ fun h =>
    (slant_sandwich s P m (Flags.rates p h)).1) y,
    mul_le_mul_of_nonneg_right (Law.mono _ fun P => Law.mono _ fun h =>
    by simp only [Law.add,Law.const_mul]; exact (slant_sandwich s P m (Flags.rates p h)).2) y⟩
end Price
end Gap.Sync

end PD3
