module

public import PD3.SnapAverage

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s : ℝ} {n r : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {W : Finset I → ℕ → ℝ}

def limitCost (s : ℝ) (n m : ℕ) (ω : Ω) :=
  (2*(m:ℝ)^4) * (crest s n ω)^2 + 2 * Phi s n ω ^ 2

theorem cost_nn (s : ℝ) (n m : ℕ) (ω : Ω) : 0 ≤ limitCost s n m ω := by
  unfold limitCost; positivity

theorem cost_int (hs : 0 < s) (n m : ℕ) :
    Integrable (limitCost s n m) (law 3 s) :=
  ((crest_integrable hs n 2).const_mul _).add ((Phi_moments hs n 2).const_mul _)

theorem error_square (h : ∀ S k, |W S k| ≤ 1) (s : ℝ) (n r : ℕ) (ω : Ω) :
    errorAt s n r W ω ^ 2 ≤ limitCost s n (Fintype.card I) ω * failure I s n r ω := by
  have e := pow_le_pow_left₀ (abs_nonneg _) (error_bound h s n r ω) 2
  rw [sq_abs,mul_pow] at e
  obtain ⟨a,b⟩ := failure_range I s n r ω
  refine e.trans (mul_le_mul ?_ (show failure I s n r ω ^ 2 ≤ failure I s n r ω by
    rw [pow_two]; exact mul_le_of_le_one_left a b) (sq_nonneg _) (cost_nn ..))
  unfold limitCost
  nlinarith only [sq_nonneg ((Fintype.card I:ℝ)^2 * crest s n ω - Phi s n ω)]

theorem gap_split (hs : 0 < s) (h : ∀ S k, |W S k| ≤ 1) (n r : ℕ) :
    Integrable (errorAt s n r W) (law 3 s) ∧
    (∫ ω, mixAt s n r W ω ∂law 3 s) - (∫ ω, snapAt s n r W ω ∂law 3 s) =
      (∫ ω, orderGap s n r (gridPay W) ω ∂law 3 s) + ∫ ω, errorAt s n r W ω ∂law 3 s := by
  have i := mix_int hs h n r
  have j := snap_int hs h n r
  have k := (gap_paid hs h zero_lt_one n r).1
  refine ⟨(i.sub j).sub k,?_⟩
  have z : Integrable (fun ω => mixAt s n r W ω - snapAt s n r W ω) (law 3 s) := i.sub j
  unfold errorAt
  rw [integral_sub z k,integral_sub i j,add_sub_cancel]

theorem cost_slow :
    ∀ᶠ s : ℝ in atTop, ∀ m : ℕ → ℕ, Polylog (fun n => (m n:ℝ)) →
      Polylog (fun n => ∫ ω, limitCost s n (m n) ω ∂law 3 s) := by
  filter_upwards [crest_slow_all,winding_slow,eventually_gt_atTop 0] with s y z hs
  intro m h
  refine ((((slow_const 2).mul (h.pow 4)).mul (y 2)).add ((slow_const 2).mul (z 2))).mono ?_
  filter_upwards with n
  rw [abs_of_nonneg (integral_nonneg (cost_nn _ _ _))]
  unfold limitCost
  rw [integral_add ((crest_integrable hs n 2).const_mul _) ((Phi_moments hs n 2).const_mul _),
    integral_const_mul,integral_const_mul]

/-- Actual sample statistics and the statistics of the resampled order
have the same asymptotics even under polylogarithmic magnification. -/
def SnapMix (s : ℝ) (R : ℕ → ℕ) :=
  ∀ m : ℕ → ℕ, Polylog (fun n => (m n:ℝ)) →
  ∀ W : ∀ n, Finset (Fin (m n)) → ℕ → ℝ, (∀ n S k, |W n S k| ≤ 1) →
    LogNegligible (fun n => (∫ ω, mixAt s n (R n) (W n) ω ∂law 3 s) -
      ∫ ω, snapAt s n (R n) (W n) ω ∂law 3 s)

theorem snap_of_reorders :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → Reorders s R → SnapMix s R := by
  filter_upwards [grid_of_reorders,failure_decay,cost_slow,eventually_gt_atTop 0] with s a b c hs
  intro k R d v
  have z := a R v
  intro m u V h
  have y : LogNegligible (fun n =>
      ∫ ω, orderGap s n (R n) (gridPay (V n)) ω ∂law 3 s) := by
    intro g w
    obtain ⟨q,l,v⟩ := z m g u w
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
    filter_upwards [v] with n f
    rw [Real.norm_eq_abs]
    exact f _ (Fintype.card_fin _) _ (h n)
  have e : LogNegligible (fun n =>
      ∫ ω, errorAt s n (R n) (V n) ω ∂law 3 s) := by
    refine LogNegligible.of_sq (LogNegligible.power (((b k R d m u).prod (c m u)).mono ?_))
    filter_upwards with n
    rw [abs_of_nonneg (sq_nonneg _)]
    have a := TailEstimate.integrated (cost_int hs n (Fintype.card (Fin (m n))))
      (failure_int (Fin (m n)) s n (R n)) (gap_split hs (h n) n (R n)).1
      (cost_nn _ _ _) (fun _ => (failure_range ..).1) (error_square (h n) _ _ _)
    rwa [Fintype.card_fin] at a
  exact (y.add e).congr (Eventually.of_forall fun n => (gap_split hs (h n) n (R n)).2.symm)

theorem snap_reorders :
    ∀ᶠ s : ℝ in atTop, ∃ (R : ℕ → ℕ) (k : ℕ), admissible k R ∧ Reorders s R ∧ SnapMix s R := by
  filter_upwards [grid_reorders,snap_of_reorders] with s h a
  obtain ⟨R,k,p,t,v,_⟩ := h
  exact ⟨R,k,⟨p,t⟩,v,a k R ⟨p,t⟩ v⟩

theorem snap_mix :
    ∀ᶠ s : ℝ in atTop, ∃ (R : ℕ → ℕ) (k : ℕ), admissible k R ∧ SnapMix s R := by
  filter_upwards [snap_reorders] with s h
  obtain ⟨R,k,p,_,a⟩ := h
  exact ⟨R,k,p,a⟩

end Marks

end PD3
