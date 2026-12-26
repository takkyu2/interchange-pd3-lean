module

public import Toth34.Model

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

/-- Independent uniform fractions on [0,1]. -/
abbrev Sticks := ℕ → unitInterval
def sticks : Measure Sticks := Measure.infinitePi fun _ => volume
instance sticks_prob : IsProbabilityMeasure sticks := by unfold sticks; infer_instance

def remainder (u : Sticks) (j : ℕ) : ℝ :=
  ∏ k ∈ range j, (1 - (u k:ℝ))

def piece (u : Sticks) (j : ℕ) : ℝ := remainder u j * (u j:ℝ)

def stickKey (w : ℕ → ℝ) (j : ℕ) : ℝ ×ₗ ℕᵒᵈ :=
  toLex (w j, OrderDual.toDual j)

/-- Only positive pieces are ranked. A smaller index wins a tie. -/
def atRank (w : ℕ → ℝ) (i j : ℕ) :=
  0 < w j ∧ ∃ T : Finset ℕ, T.card = i ∧ ∀ k, k ∈ T ↔ stickKey w j < stickKey w k

def descending (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑' j, if atRank w i j then w j else 0

def pd (u : Sticks) := descending (piece u)

def PD1 : Measure (ℕ → ℝ) := sticks.map pd

theorem remainder_zero (u : Sticks) : remainder u 0 = 1 := by simp [remainder]
theorem remainder_succ (u : Sticks) (j : ℕ) :
    remainder u (j+1) = remainder u j * (1 - (u j:ℝ)) := prod_range_succ ..

theorem remainder_nonneg (u : Sticks) (j : ℕ) : 0 ≤ remainder u j :=
  prod_nonneg fun k _ => sub_nonneg.mpr (u k).property.2

theorem piece_nonneg (u : Sticks) (j : ℕ) : 0 ≤ piece u j :=
  mul_nonneg (remainder_nonneg ..) (u j).property.1

theorem stick_partial (u : Sticks) (n : ℕ) :
    ∑ j ∈ range n, piece u j = 1 - remainder u n := by
  induction n with
  | zero => simp [remainder_zero]
  | succ n ih => rw [sum_range_succ,ih,piece,remainder_succ]; ring

theorem remainder_le (u : Sticks) (j : ℕ) : remainder u j ≤ 1 :=
  sub_nonneg.mp ((stick_partial u j) ▸
    (sum_nonneg (s := range j) (fun i _ => piece_nonneg u i)))

theorem piece_le (u : Sticks) (j : ℕ) : piece u j ≤ 1 :=
  (mul_le_of_le_one_right (remainder_nonneg ..) (u j).property.2).trans (remainder_le ..)

theorem stick_summable (u : Sticks) : Summable (piece u) :=
  summable_of_sum_range_le (piece_nonneg u) (c := 1)
    (fun n => (stick_partial u n).le.trans (sub_le_self _ (remainder_nonneg ..)))

theorem stick_le (u : Sticks) : ∑' j, piece u j ≤ 1 :=
  le_of_tendsto_of_tendsto' (stick_summable u).hasSum.tendsto_sum_nat tendsto_const_nhds
    (fun n => (stick_partial u n).le.trans (sub_le_self _ (remainder_nonneg ..)))

theorem measurable_remainder (j : ℕ) : Measurable (fun u => remainder u j) := by
  unfold remainder
  fun_prop

theorem measurable_piece (j : ℕ) : Measurable (fun u => piece u j) :=
  (measurable_remainder _).mul (measurable_subtype_coe.comp (measurable_pi_apply _))

end PD3
