module

public import PD3.PowerMaster
public import PD3.Coarsening

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {x y d s z L : ℝ}

def derivative (e : ℕ) (l : ℝ) := l * (e+1) * 4^e
def joinPrice (e : ℕ) (l : ℝ) := derivative e l + (derivative e l)^2

def joinBill (e : ℕ) (l x y : ℝ) :=
  x^(e+1) + y^(e+1) + joinPrice e l * (x^e*y+y^e*x)

theorem joinPrice_pos (e : ℕ) {l : ℝ} (u : 0 ≤ l) : 0 ≤ joinPrice e l := by
  unfold joinPrice derivative
  positivity

theorem joinBill_pos (e : ℕ) {l : ℝ} (u : 0 ≤ l) (a : 0 ≤ x) (b : 0 ≤ y) :
    0 ≤ joinBill e l x y := by
  have := joinPrice_pos e u
  unfold joinBill
  positivity

theorem join_large (e : ℕ) {l : ℝ} (u : 0 ≤ l) (a : 0 ≤ x) (b : 0 ≤ y) (k : y ≤ x)
    (t : s ≤ 2*(x+y)) (c : d^2 ≤ x*y) (h : s = x+2*d+y) (w : 0 ≤ s) :
    l * (s^(e+1) - (x^(e+1)+y^(e+1))) ≤ joinBill e l x y := by
  have r := joinPrice_pos e u
  rcases le_total s x with i|i
  · exact (mul_nonpos_of_nonneg_of_nonpos u (sub_nonpos.mpr
      ((pow_le_pow_left₀ w i _).trans (le_add_of_nonneg_right (by positivity))))).trans
      (joinBill_pos e u a b)
  have z := power_increment e a i
  have p := mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w (show s ≤ 4*x by linarith) e)
      (by positivity)) (sub_nonneg.mpr i))) u
  rw [mul_pow] at p
  have g : 2 * derivative e l * d ≤ x + derivative e l ^ 2 * y := by
    nlinarith only [sq_nonneg (x-derivative e l ^ 2*y),a,b,
      mul_le_mul_of_nonneg_left c (sq_nonneg (derivative e l)),sq_nonneg (derivative e l),
      mul_nonneg (sq_nonneg (derivative e l)) b]
  have m : derivative e l * (s-x) ≤ x + joinPrice e l*y := by
    unfold joinPrice
    rw [h]
    linarith only [g]
  have v := mul_le_mul_of_nonneg_left m (pow_nonneg a e)
  unfold derivative at v
  unfold joinBill
  simp only [pow_succ x] at p ⊢
  linarith only [p,v,mul_nonneg u (pow_nonneg b (e+1)),pow_nonneg b (e+1),
    mul_nonneg r (mul_nonneg (pow_nonneg b e) a)]

end Current.Moment

end PD3
