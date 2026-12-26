module

public import PD3.RaisedError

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

def raisedCost (s : ℝ) (n m d : ℕ) (ω : Ω) :=
  (2*(((m:ℝ)^2)^d)^2) * (crest s n ω)^(d*2) + 2 * Phi s n ω ^ (d*2)

theorem raisedCost_nn (s : ℝ) (n m d : ℕ) (ω : Ω) : 0 ≤ raisedCost s n m d ω := by
  have a := crest_nn s n ω
  have b := Phi_nonneg s n ω
  unfold raisedCost
  positivity

theorem raisedCost_int (hs : 0 < s) (n m d : ℕ) :
    Integrable (raisedCost s n m d) (law 3 s) :=
  ((crest_integrable hs n (d*2)).const_mul _).add ((Phi_moments hs n (d*2)).const_mul _)

theorem powerDiff_square (h : ∀ S k, |W S k| ≤ 1) (s : ℝ) (n r d : ℕ) (ω : Ω) :
    powerDiff s n r W d ω ^ 2 ≤ raisedCost s n (Fintype.card I) d ω * failure I s n r ω := by
  have e := pow_le_pow_left₀ (abs_nonneg _) (powerDiff_bound h s n r d ω) 2
  rw [sq_abs,mul_pow] at e
  obtain ⟨a,b⟩ := failure_range I s n r ω
  refine e.trans (mul_le_mul ?_ (show failure I s n r ω ^ 2 ≤ failure I s n r ω by
    rw [pow_two]; exact mul_le_of_le_one_left a b) (sq_nonneg _) (raisedCost_nn ..))
  unfold raisedCost
  rw [pow_mul,pow_mul]
  nlinarith only [sq_nonneg (((Fintype.card I:ℝ)^2)^d * crest s n ω^d - Phi s n ω^d)]

theorem power_split (hs : 0 < s) (h : ∀ S k, |W S k| ≤ 1) (n r d : ℕ) :
    Integrable (powerDiff s n r W d) (law 3 s) ∧
    (∫ ω, mixPower s n r W d ω ∂law 3 s) - (∫ ω, snapPower s n r W d ω ∂law 3 s) =
      (∫ ω, orderGap s n r (raisePay (gridPay W) d) ω ∂law 3 s) + ∫ ω, powerDiff s n r W d ω ∂law 3 s := by
  have i := mixPower_int hs h n r d
  have j := snapPower_int hs h n r d
  have k := (raise_paid hs h zero_lt_one d n r).1
  refine ⟨(i.sub j).sub k,?_⟩
  have z : Integrable (fun ω => mixPower s n r W d ω - snapPower s n r W d ω) (law 3 s) := i.sub j
  unfold powerDiff
  rw [integral_sub z k,integral_sub i j,add_sub_cancel]

theorem raisedCost_slow :
    ∀ᶠ s : ℝ in atTop, ∀ d : ℕ, ∀ m : ℕ → ℕ, Polylog (fun n => (m n:ℝ)) →
      Polylog (fun n => ∫ ω, raisedCost s n (m n) d ω ∂law 3 s) := by
  filter_upwards [crest_slow_all,winding_slow,eventually_gt_atTop 0] with s y z hs
  intro d m h
  refine ((((slow_const 2).mul (((h.pow 2).pow d).pow 2)).mul (y (d*2))).add ((slow_const 2).mul (z (d*2)))).mono ?_
  filter_upwards with n
  rw [abs_of_nonneg (integral_nonneg (raisedCost_nn _ _ _ _))]
  unfold raisedCost
  rw [integral_add ((crest_integrable hs n (d*2)).const_mul _) ((Phi_moments hs n (d*2)).const_mul _),
    integral_const_mul,integral_const_mul]

/-- All fixed integer moments survive reordering, with an arbitrary weight
depending on the active set and the number of marks in the cycle. -/
theorem power_mix :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → Reorders s R →
      ∀ m : ℕ → ℕ, Polylog (fun n => (m n:ℝ)) →
      ∀ W : ∀ n, Finset (Fin (m n)) → ℕ → ℝ, (∀ n S k, |W n S k| ≤ 1) →
      ∀ d : ℕ, LogNegligible (fun n =>
        (∫ ω, mixPower s n (R n) (W n) d ω ∂law 3 s) -
        ∫ ω, snapPower s n (R n) (W n) d ω ∂law 3 s) := by
  filter_upwards [raise_mix,failure_decay,raisedCost_slow,eventually_gt_atTop 0] with s a b c hs
  intro k R z v m u F h d
  have y := a R v m u F h d
  have e : LogNegligible (fun n =>
      ∫ ω, powerDiff s n (R n) (F n) d ω ∂law 3 s) := by
    refine LogNegligible.of_sq (LogNegligible.power (((b k R z m u).prod (c d m u)).mono ?_))
    filter_upwards with n
    rw [abs_of_nonneg (sq_nonneg _)]
    have t := TailEstimate.integrated (raisedCost_int hs n (Fintype.card (Fin (m n))) d)
      (failure_int (Fin (m n)) s n (R n)) (power_split hs (h n) n (R n) d).1
      (raisedCost_nn _ _ _ _) (fun _ => (failure_range ..).1) (powerDiff_square (h n) _ _ _ _)
    rwa [Fintype.card_fin] at t
  exact (y.add e).congr (Eventually.of_forall fun n => (power_split hs (h n) n (R n) d).2.symm)

end Marks

end PD3
