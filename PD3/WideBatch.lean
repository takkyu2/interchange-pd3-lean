module

public import PD3.SampleDebit
public import PD3.PrefixUpper

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}

theorem logRank_slow (q : ℕ) : Polylog (fun n => (logRank q n:ℝ)) := by
  refine ((slow_log.pow q).add (slow_const 1)).mono ?_
  filter_upwards [logSide_top.eventually (eventually_gt_atTop 0)] with n e
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (pow_nonneg e.le q)).le

theorem logRank_large (h : Polylog u) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n in atTop, u n ≤ (logRank q n:ℝ) := by
  obtain ⟨t,a⟩ := h
  filter_upwards [eventually_ge_atTop t] with q b
  filter_upwards [a] with n g
  exact (le_abs_self _).trans (g.2.trans ((pow_le_pow_right₀ (by linarith only [g.1]) b).trans
    (Nat.le_ceil _)))

theorem logRank_pos (q : ℕ) : ∀ᶠ n in atTop, 0 < logRank q n := by
  filter_upwards [logSide_top.eventually (eventually_gt_atTop 0)] with n e
  exact Nat.ceil_pos.mpr (pow_pos e _)

theorem noise_wide (h : Polylog u) :
    ∀ᶠ q : ℕ in atTop, Tendsto (fun n => u n * noise (logRank q n)) atTop (𝓝 0) := by
  filter_upwards [logRank_large ((cutAt_slow h).pow 4)] with q t
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (logSide_top.const_div_atTop 1)
  filter_upwards [t,logSide_top.eventually (eventually_gt_atTop 0)] with n e z
  rw [Real.norm_eq_abs]
  exact noise_cut z e

theorem debit_wide :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → ∀ u, Polylog u →
      ∀ᶠ q : ℕ in atTop,
        Tendsto (fun n => u n * ∫ ω, debit (Fin (logRank q n)) s n (R n) ω ∂law 3 s)
          atTop (𝓝 0) := by
  filter_upwards [weighted_loss,winding_slow,eventually_gt_atTop 0] with s t b hs
  intro k R z u v
  have a := b 1
  simp only [pow_one] at a
  filter_upwards [noise_wide (v.mul a)] with q l
  have y := ((t k R z _ (logRank_slow q)).prod v).limit
  have w := (l.const_mul 3).add y
  rw [mul_zero,zero_add] at w
  refine w.congr (fun n => ?_)
  unfold debit
  rw [integral_add ((Phi_integrable hs n).const_mul _) (loss_product _ hs n _),
    integral_const_mul,Fintype.card_fin]
  ring

end Marks

end PD3
