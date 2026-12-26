module

public import PD3.GateCharge

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

variable {g f k : S → S → ℝ}

theorem potential_sum (h : Grounded c p P)
    (a : ∀ w z, row c g w z = row c f w z + row c k w z) :
    potential c p P g = potential c p P f + potential c p P k := by
  apply h.injective
  rw [map_add]
  simp only [potential,green_eq h,drift,a,Law.add]
  funext z
  simp only [Pi.add_apply]
  split <;> simp

theorem energy_sum (h : Grounded c p P)
    (a : ∀ w z, row c g w z = row c f w z + row c k w z) :
    energy c p P g ≤ 2 * energy c p P f + 2 * energy c p P k := by
  rw [energy,potential_sum h a,energy,energy]
  unfold freshEnergy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← Law.const_mul,← Law.const_mul,← Law.add]
  refine (joint p).mono fun w => ?_
  have m : row c (correct g (potential c p P f + potential c p P k)) w z =
      row c (correct f (potential c p P f)) w z + row c (correct k (potential c p P k)) w z := by
    have q := a w z
    simp only [row,correct,Pi.add_apply] at q ⊢
    rw [q]; ring
  rw [m]
  linarith only [sq_nonneg (row c (correct f (potential c p P f)) w z -
    row c (correct k (potential c p P k)) w z)]

def charge (q : S → ℝ) (x _ : S) := q x

omit [DecidableEq S] in
theorem charge_sq (c : Wiring S G) (p : G → Law Bool) (q : S → ℝ) :
    freshEnergy c p (charge q) = ∑ z, q z ^ 2 := by
  simp [freshEnergy,charge,row]

theorem charge_energy (h : Grounded c p P) (q : S → ℝ) :
    energy c p P (charge q) ≤
      2 * ∑ z, q z ^ 2 + 4 * ∑ z, potential c p P (charge q) z * q z := by
  refine (square_correct c p (potential c p P (charge q)) (charge q)).trans_eq ?_
  rw [charge_sq,potential_work h (charge q)]
  simp only [drift,row,charge,Law.const]
  ring


end Current

end PD3
