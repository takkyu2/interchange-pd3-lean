module

public import PD3.FlatEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots Current Current.PeriodFlow Grid
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m : ℕ}

def wordScatter (d : Fin 3) (P : Finset (Point 3 n)) (w : List Bond3) :=
  scatter (restrictBox n (Period.transact (endpoint n) w)) P
    (fun x => (wordLift n w x.val d:ℝ))

def actualScatter (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (ω : Ω) :=
  scatter (physical s n ω) P (fun x => (lift s n ω x.val d:ℝ))

theorem wordScatter_bound (d : Fin 3) (P : Finset (Point 3 n)) (w : List Bond3) :
    |wordScatter d P w| ≤ 2*(Fintype.card (Point 3 n):ℝ)^2 * (w.length:ℝ)^2 := by
  let f (x : Point 3 n) := (wordLift n w x.val d:ℝ)
  have u : ∑ x, |f x| ≤ Fintype.card (Point 3 n) * (w.length:ℝ) := by
    simpa using sum_le_card_nsmul univ (fun x => |f x|) (w.length:ℝ)
      (fun _ _ => leg_cap n d w _)
  rw [wordScatter,abs_of_nonneg (scatter_nonneg ..),mul_assoc,← mul_pow]
  exact (scatter_mass ..).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => abs_nonneg _) u 2) (by norm_num))

theorem scatter_history (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (ω : Ω) :
    wordScatter d P (history s n ω) = actualScatter s d P ω := by
  unfold wordScatter actualScatter physical
  rw [box_word]
  rfl

def trialScatter (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) :=
  scatter (turn (table n s m) w) P (PeriodFlow.block (table n s m) w
    (row (table n s m).circuit.wiring (chargeAt n s m d) w))

theorem trialScatter_eq (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (w : Indices 3 n s m → Bool) :
    wordScatter d P (concatenate s (approx s (bonds 3 n) m w)) = trialScatter s d P m w := by
  rw [trialScatter,block_lift,wordScatter,restriction (σ := turn (table n s m) w)
    (f := Period.transact (endpoint n) (concatenate s (approx s (bonds 3 n) m w)))
    (enact 3 n s m (by decide) w)]

theorem scatter_limit (hs : 0 < s) (d : Fin 3) (P : Finset (Point 3 n)) :
    Integrable (actualScatter s d P) (law 3 s) ∧
    Tendsto (fun m => (joint (gates n s m)).E (trialScatter s d P m)) atTop
      (𝓝 (∫ ω, actualScatter s d P ω ∂law 3 s)) := by
  have e := trial_word (n := n) hs (k := 2) (C := 2*(Fintype.card (Point 3 n):ℝ)^2)
    (by positivity) (wordScatter d P) (wordScatter_bound d P)
  simp only [scatter_history,trial,trialScatter_eq] at e
  exact e

end MeshLift

end PD3
