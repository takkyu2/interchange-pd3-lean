module

public import PD3.TopClock

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

open Toth34.Route Current Splice
variable {X : Type} [Fintype X] [DecidableEq X] {π : Equiv.Perm X} {x : I → X}
  {i : I} {t u : ℕ}

variable {z w : X} {M G l : ℕ}

def tick (u : unitInterval) (j : ℕ) := ⌊(u:ℝ)*j⌋₊

theorem tick_le (u : unitInterval) (j : ℕ) : tick u j ≤ j :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) u.2.2)

theorem tick_start (u : unitInterval) (j : ℕ) :
    (tick u j:ℝ) ≤ (u:ℝ)*j := Nat.floor_le (mul_nonneg u.2.1 (Nat.cast_nonneg _))

theorem tick_end (u : unitInterval) (j : ℕ) :
    (u:ℝ)*j ≤ (tick u j:ℝ)+1 := (Nat.lt_floor_add_one _).le

theorem tick_mono {u v : unitInterval} (h : u ≤ v) (j : ℕ) : tick u j ≤ tick v j :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

theorem tick_error {a : ℝ} (p : 0 ≤ a) (u : unitInterval) (j : ℕ) :
    |(tick u j:ℝ)/a - (u:ℝ)*(j/a)| ≤ 1/a := by
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_nonneg p]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith only [tick_end u j],by linarith only [tick_start u j]⟩) p

def timing (I : Type) [Fintype I] (n M : ℕ) (x : ℝ) :=
  6 * (x + M / V n) + 1 / vol I + 1 / V n

theorem tick_price {a b c d u v T : ℝ}
    (h : |a-b| ≤ 3*T) (l : |c-d| ≤ 3*T)
    (p : |a-u*c| ≤ v) (q : 0 ≤ u) (r : u ≤ 1) :
    |b-u*d| ≤ 6*T + v := by
  have j : |u*c-u*d| ≤ 3*T := by
    rw [← mul_sub,abs_mul,abs_of_nonneg q]
    exact (mul_le_of_le_one_left (abs_nonneg _) r).trans l
  exact (abs_sub_le b a _).trans ((add_le_add
    (by rwa [abs_sub_comm] : |b-a| ≤ 3*T)
    ((abs_sub_le a (u*c) _).trans (add_le_add p j))).trans_eq (by ring))

theorem tick_top (h : volumeN n ≤ G*M) (p : 0 < M) (d : Injective y)
    (a : i ∈ bucket s n ω y j) (b : j < k) (u : unitInterval) :
    let π := physical s n ω
    let l := (ringAt (Marks.order π y) i).card
    |(elapsed π y i (tick u l):ℝ)/V n - (u:ℝ)*(lengthAt s n ω j / V n)| ≤
      6 * (clocks s n k M G ω y + M / V n) + 1/vol I := by
  intro π l
  have z := clock_top h p d a b (le_refl l)
  have t := clock_top h p d a b (tick_le u l)
  have e : classAt s n ω (y i) = cycleAt s n ω j := (mem_filter.mp a).2
  have f : elapsed π y i l = lengthAt s n ω j :=
    (elapsed_lap π d i).trans ((size_physical ..).trans (congrArg card e))
  change |(l:ℝ)/vol I - (elapsed π y i l:ℝ)/V n| ≤ _ at z
  rw [f] at z
  exact tick_price t z (tick_error (Nat.cast_nonneg (Fintype.card I)) u l) u.2.1 u.2.2

theorem tick_dist (h : volumeN n ≤ G*M) (p : 0 < M) (d : Injective y)
    (a : i ∈ bucket s n ω y j) (b : j < k) (u : unitInterval) :
    let π := physical s n ω
    let l := (ringAt (Marks.order π y) i).card
    |(elapsed π y i (tick u l):ℝ)/V n - (tick u (lengthAt s n ω j):ℝ)/V n| ≤
      timing I n M (clocks s n k M G ω y) := by
  intro π l
  refine (abs_sub_le _ ((u:ℝ)*(lengthAt s n ω j / V n)) _).trans
    (add_le_add (tick_top h p d a b u) ?_)
  rw [abs_sub_comm]
  exact tick_error (V_pos n).le u _

end ArcRoot

end PD3
