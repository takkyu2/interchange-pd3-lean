module

public import PD3.Selection

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (good : (G → Bool) → Prop)

variable (g : S → S → ℝ) (w : G → Bool)

/-- Total absolute flow in cycles which cannot be returned using the test. -/
def lost :=
  ∑ C ∈ internal (c.perm w) P,
    ind (¬ Accept c p P good (dead (c.perm w) P \ C) w) * |totalFlow c g C w|

theorem lost_nonneg : 0 ≤ lost c p P good g w :=
  sum_nonneg fun _ _ => mul_nonneg (ind_mem _).1 (abs_nonneg _)

theorem lost_price :
    cutPrice c P (selected c p P good) g w ≤ lost c p P good g w ^ 2 := by
  let D := dead (c.perm w) P
  let b := fun C => ind (¬ Accept c p P good (D \ C) w) * |totalFlow c g C w|
  have hb (C) (_ : C ∈ internal (c.perm w) P) : 0 ≤ b C :=
    mul_nonneg (ind_mem _).1 (abs_nonneg _)
  rw [sq]
  change _ ≤ (∑ C ∈ internal (c.perm w) P, b C) * _
  rw [sum_mul]
  refine sum_le_sum fun C h => le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum hb h) (hb C h))
  by_cases k : Accept c p P good (D \ C) w
  · simp [b,selected,show dead (c.perm w) P = D from rfl,k]
  simp [b,selected,show dead (c.perm w) P = D from rfl,k,← sq]

theorem lost_cross :
    cutPrice c P (selected c p P good) g w + omittedCross c P (selected c p P good) g w ≤
      1/4 * deadFlow c P g w ^ 2 + lost c p P good g w ^ 2 := by
  refine le_trans (b := |deadFlow c P g w| * lost c p P good g w) ?_ ?_
  · unfold cutPrice omittedCross lost
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun C _ => ?_
    by_cases k : Accept c p P good (dead (c.perm w) P \ C) w
    · simp [selected,k]
    simp only [selected,ind_false k,ind_true k,sub_zero,one_mul]
    rw [← abs_mul]
    exact le_trans (le_of_eq (by ring)) (le_abs_self _)
  have v := sq_nonneg (|deadFlow c P g w| - 2 * lost c p P good g w)
  nlinarith [sq_abs (deadFlow c P g w)]

theorem price_restore :
    oneCost c P (selected c p P good) (fun _ _ => g) w +
    cutPrice c P (selected c p P good) g w = deadSquares c P g w := by
  unfold oneCost cutPrice deadSquares
  rw [← sum_add_distrib]
  exact sum_congr rfl fun C _ => by unfold totalFlow row; ring

end Current

end PD3
