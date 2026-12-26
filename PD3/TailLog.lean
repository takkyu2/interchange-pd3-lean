module

public import PD3.TailMixed

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Gap.Wind Real TailEstimate

theorem mixed_cut_power :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k → ∀ e : ℕ, ∃ z : ℕ → ℝ, PowerDecay z ∧
      ∀ᶠ n in atTop, ∀ M : ℕ, M^k * side n ≤ volumeN n ^ k →
      ∀ Y : Ω → ℝ, Integrable Y (law 3 s) → (∀ ω, 0 ≤ Y ω) →
      (∀ ω, Y ω ≤ shortEnergy s n M ω * Phi s n ω ^ e) →
      (∫ ω, Y ω ∂law 3 s) ≤ z n := by
  filter_upwards [short_winding_powers,winding_moments,eventually_gt_atTop 0] with s v w hs
  intro k p e
  obtain ⟨z,b,y⟩ := v k p
  obtain ⟨r,x⟩ := w (2*e)
  refine ⟨_,(b.prod (slow_log.pow r)).sqrt,?_⟩
  filter_upwards [y,x] with n hn l
  intro M h Y i a u
  have j := hn M h
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  refine (by_short hs M e i a u).trans ?_
  have z₀ := (integral_nonneg (μ := law 3 s) (short_nn s n M)).trans j
  rw [Real.sq_sqrt (mul_nonneg (pow_nonneg (logSide_nn n) _) z₀),mul_comm]
  exact mul_le_mul l j (integral_nonneg (short_nn s n M)) (pow_nonneg (logSide_nn n) _)

/-- At an adjustable polylogarithmic cutoff every fixed mixed moment
carrying one copy of the short energy is negligible. -/
theorem mixed_cut_log :
    ∀ᶠ s : ℝ in atTop, ∀ e r : ℕ, ∃ (ℓ : ℕ) (z : ℕ → ℝ), Tendsto z atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ M : ℕ, M * logSide n^ℓ ≤ V n →
      ∀ Y : Ω → ℝ, Integrable Y (law 3 s) → (∀ ω, 0 ≤ Y ω) →
      (∀ ω, Y ω ≤ shortEnergy s n M ω * Phi s n ω ^ e) →
      logSide n^r * (∫ ω, Y ω ∂law 3 s) ≤ z n := by
  filter_upwards [short_winding_log_bound,winding_moments,eventually_gt_atTop 0] with s v w hs
  intro e r
  obtain ⟨k,u⟩ := w (2*e)
  obtain ⟨ℓ,z,t,b⟩ := v (r*2+k)
  have j := t.sqrt
  rw [sqrt_zero] at j
  refine ⟨ℓ,_,j,?_⟩
  filter_upwards [b,u] with n hn l
  intro M h Y i a y
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow,← pow_mul]
  refine (mul_le_mul_of_nonneg_left (by_short hs M e i a y)
    (pow_nonneg (logSide_nn n) (r*2))).trans ?_
  have t₀ := hn M h
  have z₀ := (mul_nonneg (pow_nonneg (logSide_nn n) (r*2+k))
    (integral_nonneg (μ := law 3 s) (short_nn s n M))).trans t₀
  rw [Real.sq_sqrt z₀]
  refine le_trans ?_ t₀
  rw [pow_add,mul_assoc,mul_comm (logSide n^k)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left l (integral_nonneg (short_nn s n M))) (pow_nonneg (logSide_nn n) _)

open Gap.Wind TailEstimate

theorem short_winding_moments_log :
    ∀ᶠ s : ℝ in atTop, ∀ e r : ℕ, ∃ ℓ : ℕ, ∀ M : ℕ → ℕ,
      (∀ᶠ n in atTop, M n * logSide n^ℓ ≤ V n) →
      Tendsto (fun n => logSide n^r * ∫ ω, shortEnergy s n (M n) ω ^ (e+1) ∂law 3 s)
        atTop (𝓝 0) := by
  filter_upwards [mixed_cut_log,eventually_gt_atTop 0] with s v hs
  intro e r
  obtain ⟨ℓ,z,t,b⟩ := v e r
  refine ⟨ℓ,fun M m => squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (pow_nonneg (logSide_nn n) r)
      (integral_nonneg fun ω => pow_nonneg (short_nn s n (M n) ω) _)) ?_ t⟩
  filter_upwards [b,m] with n hn y
  exact hn _ y _ (part_moments hs n (e+1) (fun C => C.card ≤ M n))
    (fun ω => pow_nonneg (short_nn ..) _) (fun ω => high_le (short_nn ..) le_rfl
      (part_le_Phi s n ω (fun C => C.card ≤ M n)) e)

theorem rank_winding_moments_log :
    ∀ᶠ s : ℝ in atTop, ∀ e r : ℕ, ∃ ℓ : ℕ, ∀ K : ℕ → ℕ,
      (∀ᶠ n in atTop, logSide n^ℓ ≤ K n + 1) →
      Tendsto (fun n => logSide n^r * ∫ ω, windTail s n (K n) ω ^ (e+1) ∂law 3 s)
        atTop (𝓝 0) := by
  filter_upwards [short_winding_moments_log,eventually_gt_atTop 0] with s v hs
  intro e r
  obtain ⟨ℓ,b⟩ := v e r
  refine ⟨ℓ,fun K m => ?_⟩
  let M := fun n => volumeN n / (K n + 1)
  have u : ∀ᶠ n in atTop, M n * logSide n ^ ℓ ≤ V n := by
    filter_upwards [m] with n h
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
      (by unfold V M; exact_mod_cast Nat.div_mul_le_self (volumeN n) (K n+1))
  refine squeeze_zero (fun n => mul_nonneg (pow_nonneg (logSide_nn n) r)
    (integral_nonneg fun ω => pow_nonneg (windTail_bounds ..).1 _)) (fun n => ?_) (b M u)
  exact mul_le_mul_of_nonneg_left (integral_mono (windTail_moments hs n (K n) _)
    (part_moments hs n (e+1) (fun C => C.card ≤ M n)) (fun ω =>
      pow_le_pow_left₀ (windTail_bounds ..).1 (windTail_short ..) _)) (pow_nonneg (logSide_nn n) r)

end PD3
