module

public import PD3.RootShift

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real

def radius (x : Loc) : ℕ := univ.sup fun i => (x i).natAbs

theorem le_radius (x : Loc) (i : Fin 3) : (x i).natAbs ≤ radius x :=
  Finset.le_sup (f := fun j => (x j).natAbs) (mem_univ _)

@[simp] theorem radius_zero : radius 0 = 0 := by simp [radius]

theorem radius_subadditive (x y : Loc) : radius (x+y) ≤ radius x + radius y := by
  apply Finset.sup_le
  intro i _
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (le_radius x i) (le_radius y i))

@[simp] theorem radius_neg (x : Loc) : radius (-x) = radius x := by simp [radius]

@[simp] theorem radius_step (i : Fin 3) : radius (step i) = 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases h : j = i <;> simp [step,h]
  simpa [step] using le_radius (step i) i

def moves (n : ℕ) : List Bond3 → Loc → ℕ
  | [], _ => 0
  | e::w, x => radius (jump n e x) + moves n w (Equiv.swap e.1 (endpoint n e) x)

theorem moves_score (n : ℕ) (w : List Bond3) (x : Loc) (u : ℝ) :
    score n (fun z => u * (radius z : ℝ)) w x = u * (moves n w x:ℝ) := by
  induction w generalizing x with
  | nil => simp [score,moves]
  | cons e w ih => simp [score,moves,ih,mul_add]

theorem lift_bound (n : ℕ) (w : List Bond3) (x : Loc) :
    radius (wordLift n w x) ≤ moves n w x := by
  induction w generalizing x with
  | nil => simp [wordLift,moves]
  | cons e w ih =>
    rw [wordLift,moves]
    exact (radius_subadditive ..).trans (Nat.add_le_add_left (ih _) _)

def legMoves (s : ℝ) (n : ℕ) (ω : Ω) (j : ℕ) : ℕ :=
  moves n (history s n ω) ((box s n ω)^[j] 0)

def travel (s : ℝ) (n k : ℕ) (ω : Ω) : ℕ := ∑ j ∈ range k, legMoves s n ω j

theorem legMoves_meas (s : ℝ) (n j : ℕ) : Measurable (fun ω => legMoves s n ω j) := by
  simp_rw [legMoves,box_word]
  exact history_measurable s n (fun w => moves n w ((execute n w)^[j] 0))

theorem travel_meas (s : ℝ) (n k : ℕ) : Measurable (travel s n k) :=
  Finset.measurable_fun_sum _ fun j _ => legMoves_meas s n j

theorem travel_mono (s : ℝ) (n : ℕ) (ω : Ω) {a b : ℕ} (h : a ≤ b) :
    travel s n a ω ≤ travel s n b ω :=
  sum_le_sum_of_subset (range_mono h)

theorem travel_succ (s : ℝ) (n k : ℕ) (ω : Ω) :
    travel s n (k+1) ω = travel s n k ω + legMoves s n ω k := sum_range_succ ..

theorem radius_S (s : ℝ) (n k : ℕ) (ω : Ω) :
    radius (S s n ω 0 k) ≤ travel s n k ω := by
  induction k with
  | zero => simp [S,travel]
  | succ k ih =>
    rw [travel_succ,S,sum_range_succ]
    exact (radius_subadditive ..).trans (Nat.add_le_add ih (lift_bound ..))

/-- The number of actual moves on each leg has Poisson(6s) MGF, including
when that leg is reached during the repeated traversal of a finite cycle. -/
theorem moves_mgf {s : ℝ} (hs : 0 < s) (n j : ℕ) (u : ℝ) :
    Integrable (fun ω => exp (u * (legMoves s n ω j:ℝ))) (law 3 s) ∧
    (∫ ω, exp (u * (legMoves s n ω j:ℝ)) ∂law 3 s) = exp (6*s*(exp u-1)) := by
  have e := shifted_exponential hs n j (fun z => u * (radius z : ℝ)) (by simp)
  have b : logMoment (fun z => u * (radius z : ℝ)) = 6*(exp u - 1) := by
    simp [logMoment]
    ring
  simp_rw [moves_score,b,show s*(6*(exp u-1)) = 6*s*(exp u-1) by ring] at e
  exact e

end PD3
