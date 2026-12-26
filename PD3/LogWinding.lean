module

public import PD3.LogTerm

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Gap Gap.Wind Pin PD3.Dyadic

theorem logSide_nn (n : ℕ) : 0 ≤ logSide n :=
  Real.log_nonneg (by linarith only [sideR_ge n])

/-- Simultaneous bounds for all length cutoffs. One may prescribe
any logarithmic power as a multiplier of the expected winding energy. -/
theorem short_winding_log_bound :
    ∀ᶠ s : ℝ in atTop, ∀ r : ℕ, ∃ (ℓ : ℕ) (z : ℕ → ℝ), Tendsto z atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ M : ℕ, M * logSide n^ℓ ≤ V n →
        logSide n^r * (∫ ω, shortEnergy s n M ω ∂law 3 s) ≤ z n := by
  filter_upwards [log_return,simple_moment,eventually_gt_atTop 0] with s h b hs
  obtain ⟨k,w⟩ := b
  intro r
  have u := (slow_log.pow r).mul ((slow_const 4).mul scales_small)
  obtain ⟨ℓ,a,c,e,v,l,t,j⟩ := h _ (u.mul (coefficient_small hs k))
  have y := ((shallow_rapid hs v).power.prod (slow_log.pow r)).limit.add (log_term hs k u l t)
  rw [add_zero] at y
  refine ⟨ℓ,_,y,?_⟩
  filter_upwards [j,w] with n hn q
  intro M hz
  refine (mul_le_mul_of_nonneg_left
    (compare_short hs (pay_test hs hn.1 hn.2.1 (hn.2.2 M hz) q))
    (pow_nonneg (logSide_nn n) r)).trans_eq ?_
  rw [mul_add,← mul_assoc]

theorem short_winding_log :
    ∀ᶠ s : ℝ in atTop, ∀ r : ℕ, ∃ ℓ : ℕ, ∀ M : ℕ → ℕ,
      (∀ᶠ n in atTop, M n * logSide n^ℓ ≤ V n) →
      Tendsto (fun n => logSide n^r * ∫ ω, shortEnergy s n (M n) ω ∂law 3 s)
        atTop (𝓝 0) := by
  filter_upwards [short_winding_log_bound] with s h
  intro r
  obtain ⟨ℓ,z,t,b⟩ := h r
  refine ⟨ℓ,fun M m => squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (pow_nonneg (logSide_nn n) r) (integral_nonneg (short_nn s n (M n)))) ?_ t⟩
  exact (b.and m).mono fun n u => u.1 _ u.2


end PD3
