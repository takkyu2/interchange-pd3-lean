module

public import PD3.ClockLeg

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots
set_option synthInstance.maxSize 512
variable {s : ℝ} {n : ℕ}

open Current Current.PeriodFlow

theorem leg_cap (n : ℕ) (d : Fin 3) (w : List Bond3) (x : Loc) :
    |(wordLift n w x d:ℝ)| ≤ w.length := by
  induction w generalizing x with
  | nil => simp [wordLift]
  | cons e w ih =>
    have k : |(jump n e x d:ℝ)| ≤ 1 := by
      simp only [jump,Pi.sub_apply]
      by_cases b : d = e.2 <;> split_ifs <;> norm_num [step,b]
    simp only [wordLift,Pi.add_apply,Int.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_comm (w.length:ℝ)]
    exact (abs_add_le ..).trans (add_le_add k (ih _))

def raw (d : Fin 3) (P : Finset (Point 3 n)) (w : List Bond3) :=
  PeriodFlow.weighted (restrictBox n (Period.transact (endpoint n) w)) P
    (fun x => (wordLift n w x.val d:ℝ))

def actual (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (ω : Ω) :=
  PeriodFlow.weighted (physical s n ω) P (fun x => (lift s n ω x.val d:ℝ))

theorem raw_bound (d : Fin 3) (P : Finset (Point 3 n)) (w : List Bond3) :
    |raw d P w| ≤ ((Fintype.card (Point 3 n):ℝ) + 2) * (Fintype.card (Point 3 n):ℝ)^2 *
      (w.length:ℝ)^2 := by
  rw [mul_assoc,← mul_pow]
  exact weighted_bound _ (fun _ => leg_cap n d w _)

theorem raw_history (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (ω : Ω) :
    raw d P (history s n ω) = actual s d P ω := by
  unfold raw actual physical
  rw [box_word]
  rfl

abbrev gates (n : ℕ) (s : ℝ) (m : ℕ) := prior s (bonds 3 n) (bin m)

def sample (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ) (w : Indices 3 n s m → Bool) :=
  PeriodFlow.weighted (turn (table n s m) w) P (PeriodFlow.block (table n s m) w
    (row (table n s m).circuit.wiring (chargeAt n s m d) w))

theorem sample_eq (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) :
    raw d P (concatenate s (approx s (bonds 3 n) m w)) = sample s d P m w := by
  rw [sample,block_lift,raw,restriction (σ := turn (table n s m) w)
    (f := Period.transact (endpoint n) (concatenate s (approx s (bonds 3 n) m w)))
    (enact 3 n s m (by decide) w)]

theorem weighted_limit (hs : 0 < s) (d : Fin 3) (P : Finset (Point 3 n)) :
    Integrable (actual s d P) (law 3 s) ∧
    Tendsto (fun m => (joint (gates n s m)).E (sample s d P m)) atTop
      (𝓝 (∫ ω, actual s d P ω ∂law 3 s)) := by
  have e := trial_word (n := n) hs (k := 2) (C :=
    ((Fintype.card (Point 3 n):ℝ) + 2) * (Fintype.card (Point 3 n):ℝ)^2)
    (by positivity) (raw d P) (raw_bound d P)
  simp only [raw_history,trial,sample_eq] at e
  exact e

end MeshLift


end PD3
