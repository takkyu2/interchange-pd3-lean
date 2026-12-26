module

public import PD3.QuietMean

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s d C A η Q : ℝ} {n r m k M : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] {y : I → Point 3 n} {ω : Ω}

def balanceCut (s : ℝ) (n : ℕ) (u : ℝ) := (cutAt n (u * ∫ ω, rent s n ω ∂law 3 s)) ^ 2

theorem balanceCut_pos (s : ℝ) (n : ℕ) (u : ℝ) : 0 < balanceCut s n u :=
  pow_pos (cutAt_pos ..) 2

theorem balanceCut_small {u : ℕ → ℝ} (h : Polylog u)
    (v : Polylog (fun n => ∫ ω, rent s n ω ∂law 3 s)) :
    Polylog (fun n => balanceCut s n (u n)) :=
  ((slow_const 1).add (slow_log.mul (h.mul v)).abs).pow _

theorem trim_cost (s : ℝ) (m : ℕ) (u : ℝ) (z : 0 < logSide n) :
    let C := trim s n m u
    u * (4*(m:ℝ)^2/C^2 * ∫ ω, crest s n ω^2 ∂law 3 s) ≤ 1/logSide n := by
  intro C
  apply le_trans _ (cutAt_price (x := penaltyTerm s n m u) z)
  unfold C trim
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  unfold penaltyTerm
  exact le_of_eq (by ring)

theorem quiet_apply (hs : 0 < s) (p : 0 < η) (o : η ≤ Nm s n / V n)
    (h : |d| ≤ 1 / envelope η) (q : 0 < Q)
    (v : r ≤ M) (z : V n / Q < M+1) (b : 0 < m)
    {u e : ℝ} (l : 0 ≤ u) (a : 0 < logSide n)
    (g : |∫ ω, orderGap s n r (quietPay (I := Fin m) d (trim s n m u)) ω ∂law 3 s| ≤ e) :
    let A := balanceCut s n u
    let C := trim s n m u
    d * (u * tiltCost s n) ≤
      1/logSide n + 1/logSide n +
      ((u*(1+A^3))*(∫ ω, shortEnergy s n M ω ∂law 3 s) +
        (u*(1+A^3)*chargeRate Q 6 η) * (∫ ω, debit (Fin m) s n r ω ∂law 3 s)) +
      (u * mismatch m A C) * (∫ ω, failure (Fin m) s n r ω ∂law 3 s) + u*e := by
  intro A C
  have c : 0 < C := cutAt_pos ..
  have upper := mul_le_mul_of_nonneg_left
    (quiet_inequality hs p o h (balanceCut_pos s n u) c q v z b) l
  have t : u * ((∫ ω, rent s n ω ∂law 3 s)/A) ≤ 1/logSide n := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans (cutAt_price a)
  have i : -(∫ ω, orderGap s n r (quietPay (I := Fin m) d C) ω ∂law 3 s) ≤ e :=
    (neg_le_abs _).trans g
  rw [mul_left_comm d u]
  refine upper.trans ?_
  rw [sub_eq_add_neg,mul_add,mul_add,mul_add,mul_add]
  refine add_le_add (add_le_add (add_le_add (add_le_add (trim_cost s m u a) t)
    (le_of_eq ?_)) (le_of_eq ?_)) (mul_le_mul_of_nonneg_left i l)
  · ring
  ring

end Marks

end PD3
