module

public import PD3.RaisePay

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s C A H B : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}
  {W : Finset I → ℕ → ℝ}

theorem raise_error (b : ∀ S k, |W S k| ≤ 1) (p : 0 < C) (e : ℕ) (s : ℝ) (n r : ℕ) (ω : Ω) :
    |orderGap s n r (raisePay (gridPay W) e) ω - orderGap s n r (raised W C e) ω| ≤
      (4*((Fintype.card I:ℝ)^2)^e/C^2)*crest s n ω^(e+1) := by
  let σ := physical s n ω
  let f (x : I → Point 3 n) := assess x r (raisePay (gridPay W) e) (mass n) (actual s n ω) σ
  let g (x : I → Point 3 n) := assess x r (raised W C e) (mass n) (actual s n ω) σ
  have h (x) (ρ) : |f x ρ - g x ρ| ≤ (2*((Fintype.card I:ℝ)^2)^e/C^2)*crest s n ω^(e+1) :=
    remove_raised b p s n ω x _ _ _ e
  rw [orderGap,orderGap,delta,delta,← Law.sub]
  refine (abs_mean _ ?_).trans_eq (Law.const ..)
  intro x
  let ν := shuffle (roster σ x r)
  change |ν.E (f x) - f x (order σ x) - (ν.E (g x) - g x (order σ x))| ≤ _
  rw [sub_sub_sub_comm,← ν.sub]
  exact (abs_sub ..).trans ((add_le_add ((abs_mean ν (h x)).trans_eq (Law.const ..))
    (h x _)).trans_eq (by ring))

theorem raise_paid (hs : 0 < s) (b : ∀ S k, |W S k| ≤ 1) (p : 0 < C) (e : ℕ) (n r : ℕ) :
    Integrable (orderGap s n r (raisePay (gridPay W) e)) (law 3 s) ∧
    |∫ ω, orderGap s n r (raisePay (gridPay W) e) ω ∂law 3 s| ≤
      |∫ ω, orderGap s n r (raised W C e) ω ∂law 3 s| +
        (4*((Fintype.card I:ℝ)^2)^e/C^2) * ∫ ω, crest s n ω^(e+1) ∂law 3 s := by
  let f := orderGap s n r (raisePay (gridPay W) e)
  let g := orderGap s n r (raised W C e)
  have a (U : Payoff I) : Measurable (orderGap s n r U) := measurable_obs s n fun _ ρ z =>
    delta (restrictBox n ρ) r (fun x _ => (z x.val 0:ℝ) / Real.sqrt (V n)) U
  have u : Integrable g (law 3 s) := orderGap_int (raise_bd (bounded_block b p.le) e) s n r
  have v := (crest_integrable hs n (e+1)).const_mul (4*((Fintype.card I:ℝ)^2)^e/C^2)
  have y : Integrable (fun ω => f ω - g ω) (law 3 s) :=
    v.mono' ((a _).sub (a _)).aestronglyMeasurable (ae_of_all _ fun ω =>
      by rw [Real.norm_eq_abs]; exact raise_error b p e s n r ω)
  have t : Integrable f (law 3 s) := by
    have z : Integrable (fun ω => f ω - g ω + g ω) (law 3 s) := y.add u
    simpa using z
  refine ⟨t,?_⟩
  have j := (abs_integral_le_integral_abs (μ := law 3 s) (f := fun ω => f ω - g ω)).trans
    (integral_mono y.abs v (raise_error b p e s n r))
  rw [integral_sub t u,integral_const_mul] at j
  simpa [f,g,add_comm] using (abs_sub_le (∫ ω, f ω ∂law 3 s) (∫ ω, g ω ∂law 3 s) 0).trans
    (add_le_add j le_rfl)

def penaltyPower (s : ℝ) (n m e : ℕ) (u : ℝ) :=
  u * (4 * ((m:ℝ)^2)^e) * ∫ ω, crest s n ω^(e+1) ∂law 3 s

def powerTrim (s : ℝ) (n m e : ℕ) (u : ℝ) := cutAt n (penaltyPower s n m e u)

theorem powerTrim_small (e : ℕ) {m : ℕ → ℕ} {u : ℕ → ℝ}
    (y : Polylog (fun n => (m n:ℝ))) (w : Polylog u)
    (h : Polylog (fun n => ∫ ω, crest s n ω^(e+1) ∂law 3 s)) :
    Polylog (fun n => powerTrim s n (m n) e (u n)) :=
  (slow_const 1).add (slow_log.mul ((w.mul ((slow_const 4).mul ((y.pow 2).pow e))).mul h)).abs

theorem weighted_raise (e : ℕ) (hs : 0 < s) (b : ∀ S k, |W S k| ≤ 1) (g : 0 < logSide n) (u : ℝ) :
    let C := powerTrim s n (Fintype.card I) e u
    |u * ∫ ω, orderGap s n r (raisePay (gridPay W) e) ω ∂law 3 s| ≤
      |u| * |∫ ω, orderGap s n r (raised W C e) ω ∂law 3 s| + 1 / logSide n := by
  intro C
  have p : 0 < C := cutAt_pos ..
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (raise_paid hs b p e n r).2 (abs_nonneg u)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl (le_trans ?_ (cutAt_price (x := penaltyPower s n (Fintype.card I) e u) g))
  have z : 0 ≤ ∫ ω, crest s n ω^(e+1) ∂law 3 s := integral_nonneg fun _ => pow_nonneg (crest_nn ..) _
  unfold penaltyPower
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*((Fintype.card I:ℝ)^2)^e),
    abs_of_nonneg z]
  unfold C powerTrim penaltyPower
  exact le_of_eq (by ring)


theorem raise_mix :
    ∀ᶠ s : ℝ in atTop, ∀ R, Reorders s R →
    ∀ m : ℕ → ℕ, Polylog (fun n => (m n:ℝ)) →
    ∀ W : ∀ n, Finset (Fin (m n)) → ℕ → ℝ, (∀ n S k, |W n S k| ≤ 1) → ∀ e : ℕ,
    LogNegligible (fun n => ∫ ω,
      orderGap s n (R n) (raisePay (gridPay (W n)) e) ω ∂law 3 s) := by
  filter_upwards [crest_slow_all,eventually_gt_atTop 0] with s v hs
  intro R f m y W h e u w
  let C (n) := powerTrim s n (m n) e (u n)
  have slow : Polylog C := powerTrim_small e y w (v (e+1))
  have B := (y.pow 2).mul (slow.pow 2)
  have H := (y.pow 2).mul ((slow_const 2).mul slow)
  obtain ⟨z,t,o⟩ := f m _ _ y (B.pow e) ((H.mul (slow_const (e:ℝ))).mul (B.pow (e-1)))
  have a := (t.prod w.abs).limit.add (logSide_top.const_div_atTop 1)
  rw [zero_add] at a
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a
  filter_upwards [o,logSide_top.eventually (eventually_gt_atTop 0)] with n c l
  have q : 0 < C n := cutAt_pos ..
  rw [Real.norm_eq_abs]
  refine (weighted_raise e hs (h n) l (u n)).trans ?_
  rw [Fintype.card_fin]
  refine add_le_add (mul_le_mul_of_nonneg_left (c (by positivity) (by positivity)
    (Fin (m n)) (Fintype.card_fin _) (raised (W n) (C n) e) ?_ ?_) (abs_nonneg _)) le_rfl
  · simpa only [Fintype.card_fin,raised] using raise_bd (bounded_block (h n) q.le) e
  simpa only [Fintype.card_fin,raised] using
    raise_reg (bounded_block (h n) q.le) (regular_block (h n) q.le) e

end Marks

end PD3
