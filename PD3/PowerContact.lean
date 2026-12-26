module

public import PD3.ArcCross
public import PD3.TrackCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {x y d s z L : ℝ}

/-- Change of the radial power when a single vector is removed.
Here x = ‖u‖², y = ‖v‖², d = ⟨u,v⟩, s = ‖u-v‖². -/
theorem contact_power (e : ℕ) (a : 0 ≤ x) (b : 0 ≤ y) (c : d^2 ≤ x*y)
    (h : s = x-2*d+y) (l : 2*(x+y) ≤ L) :
    |(s^e-x^e)*d| ≤ 3*e*L^e*y := by
  have p : 0 ≤ L := (by positivity : 0 ≤ 2*(x+y)).trans l
  have i : 2*|d| ≤ x+y := by
    nlinarith only [sq_abs d,c,sq_nonneg (x-y),abs_nonneg d,a,b]
  have j : |s| ≤ L := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self d,neg_le_abs d]
  have k : |(s-x)*d| ≤ 3*L*y := by
    rw [show (s-x)*d = y*d - 2*d^2 by rw [h]; ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_nonneg b,abs_of_nonneg (by positivity : 0 ≤ 2*d^2)]
    linarith only [mul_le_mul_of_nonneg_left i b,mul_le_mul_of_nonneg_right l b,
      c,mul_nonneg a b,sq_nonneg y]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show (s^(e+1)-x^(e+1))*d = s*((s^e-x^e)*d)+x^e*((s-x)*d) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul s,abs_mul (x^e),abs_of_nonneg (pow_nonneg a _)]
    have u : x^e ≤ L^e := pow_le_pow_left₀ a (by linarith) _
    refine (add_le_add (mul_le_mul j ih (abs_nonneg _) p)
      (mul_le_mul u k (abs_nonneg _) (pow_nonneg p _))).trans_eq ?_
    push_cast
    ring

theorem contact_lower (e : ℕ) (a : 0 ≤ x) (b : 0 ≤ y) (c : d^2 ≤ x*y)
    (h : s = x-2*d+y) (l : 2*(x+y) ≤ L) (u : 0 ≤ s) :
    x^e*d ≤ s^e*(d-y) + (3*e+1)*L^e*y := by
  have t := contact_power e a b c h l
  have w : s ≤ L := by
    nlinarith only [c,sq_nonneg (x-y),a,b,h,l]
  linarith only [neg_le_abs ((s^e-x^e)*d),t,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u w e) b]

end Current.Moment

end PD3
