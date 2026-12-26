module

public import PD3.UnseenCross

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

def quietDelta (d C : ℝ) (S : Finset I) (σ : Equiv.Perm I) (a : I → ℝ) :=
  (shuffle S).E (fun ρ => quietPay d C S ρ a a) - quietPay d C S σ a a

theorem quiet_delta_bd (h : |d| ≤ 1/8) (z : 0 < C)
    (S : Finset I) (σ : Equiv.Perm I) (a : I → ℝ) :
    quietDelta d C S σ a ≤ 2*(Fintype.card I:ℝ)^2*C^2 := by
  have v (ρ) := quiet_bounded h z.le S ρ a a
  exact (le_abs_self _).trans ((abs_sub ..).trans
    ((add_le_add ((abs_mean (shuffle S) v).trans_eq (Law.const ..)) (v σ)).trans_eq (by ring)))

theorem quiet_delta (h : |d| ≤ 1/8) (z : 0 < C)
    (S : Finset I) (σ : Equiv.Perm I) (a : I → ℝ)
    {H R : ℝ} (y : 0 ≤ R) (b : ∀ i, a i ^ 2 ≤ R)
    (f : moment S (lineWeight d S.card) σ a ≤ H) :
    moment S (lineWeight d S.card) σ a + quietDelta d C S σ a ≤
      (4*(Fintype.card I:ℝ)^2/C^2)*R^2 + (1+H)*min 1 |T S a| := by
  let g := quiet (T S a)
  let W := byCard (I := I) (lineWeight d)
  let u ρ := moment S (lineWeight d S.card) ρ a
  let e := (2*(Fintype.card I:ℝ)^2/C^2)*R^2
  have i (ρ) : |g*u ρ - quietPay d C S ρ a a| ≤ e := by
    change |g*gridPay W S ρ a a - g*blockPay W C S ρ a a| ≤ e
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ g from (quiet_range _).1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (quiet_range _).2).trans
      (remove_block (W := W) (fun U => line_bound h U.card) z y b S ρ a)
  have v := (shuffle S).mono (fun ρ => neg_le_of_abs_le (i ρ))
  rw [Law.const,Law.sub,Law.const_mul,show (shuffle S).E u = _ from line_exact S d a] at v
  have t := le_of_abs_le (i σ)
  have m : g*(d*T S a^2) ≤ min 1 |T S a| := quiet_small h _
  have k := mul_le_mul_of_nonneg_left f (le_min zero_le_one (abs_nonneg (T S a)))
  unfold quietDelta
  dsimp only [g,u,quiet,e] at t v m
  simp only [div_eq_mul_inv] at t v ⊢
  linarith only [v,t,m,k]

def rent (s : ℝ) (n : ℕ) (ω : Ω) :=
  3*(1+Phi s n ω ^ 2) + windCount s n ω

def mismatch (m : ℕ) (A C : ℝ) := A + 2*(m:ℝ)^2*C^2

theorem quiet_failure (p : 0 < A) (s : ℝ) (n : ℕ) (ω : Ω) :
    Phi s n ω ≤ rent s n ω / A + A := by
  rw [← sub_le_iff_le_add,le_div_iff₀ p,rent]
  nlinarith only [sq_nonneg (A-Phi s n ω),sq_nonneg A,sq_nonneg (Phi s n ω),
    (windCount_bounds s n ω).1]


theorem quiet_price (p : 0 < A) (h : |d| ≤ 1/8) (z : 0 < C)
    (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :
    let S := liveSet s n ω r y
    let a := entries s n ω y
    snapped s n ω r y (lineWeight d S.card) +
      quietDelta d C S (order (physical s n ω) y) a ≤
      (4*(Fintype.card I:ℝ)^2/C^2)*crest s n ω^2 + rent s n ω / A +
      A^3*(Phi s n ω - snapped s n ω r y (fun _ => 1)) +
      mismatch (Fintype.card I) A C * ind (defect (physical s n ω) y r) := by
  intro S a
  have f : snapped s n ω r y (lineWeight d S.card) ≤ Phi s n ω :=
    (le_abs_self _).trans (snapped_le _ (line_bound h _))
  have i : 0 ≤ Phi s n ω - snapped s n ω r y (fun _ => 1) :=
    sub_nonneg.mpr ((le_abs_self _).trans (snapped_le _ (fun _ => by simp)))
  by_cases b : defect (physical s n ω) y r
  · rw [ind_true b,mul_one,mismatch]
    have t := quiet_delta_bd h z S (order (physical s n ω) y) a
    have j : 0 ≤ (4*(Fintype.card I:ℝ)^2/C^2)*crest s n ω^2 := by positivity
    linarith only [j,t,f,quiet_failure p s n ω,mul_nonneg (pow_nonneg p.le 3) i]
  rw [ind_false b,mul_zero,add_zero,← snap_exact b]
  have v := quiet_delta h z S (order (physical s n ω) y) a
    (crest_nn s n ω) (entries_sq s n ω y) ((snap_exact b _).le.trans f)
  refine v.trans ?_
  rw [show T S a = -omitted s n r ω y from by
    exact (signed_exact b).trans (eq_neg_of_add_eq_zero_left (signed_zero s n r ω y)),
    abs_neg,add_assoc]
  exact add_le_add le_rfl
    (small_part p (windCount_bounds ..).1 i (unseen_cross s n r ω y))


end Marks

end PD3
