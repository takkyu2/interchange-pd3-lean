module

public import PD3.LogWinding

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Gap Gap.Wind

theorem rank_winding_log_bound :
    ∀ᶠ s : ℝ in atTop, ∀ r : ℕ, ∃ (ℓ : ℕ) (z : ℕ → ℝ), Tendsto z atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ K : ℕ, logSide n^ℓ ≤ K+1 →
        logSide n^r * (∫ ω, windTail s n K ω ∂law 3 s) ≤ z n := by
  filter_upwards [short_winding_log_bound,eventually_gt_atTop 0] with s h hs
  intro r
  obtain ⟨ℓ,z,t,b⟩ := h r
  refine ⟨ℓ,z,t,?_⟩
  filter_upwards [b] with n hn
  intro K hK
  refine (mul_le_mul_of_nonneg_left (windTail_mean hs n K) (pow_nonneg (logSide_nn n) r)).trans
    (hn _ ?_)
  exact (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)).trans
    (by unfold V; exact_mod_cast Nat.div_mul_le_self (volumeN n) (K+1))

/-- For each logarithmic power one can retain a polylogarithmic
number of ranks so that the corresponding weighted tail vanishes in L¹. -/
theorem rank_winding_log :
    ∀ᶠ s : ℝ in atTop, ∀ r : ℕ, ∃ ℓ : ℕ, ∀ K : ℕ → ℕ,
      (∀ᶠ n in atTop, logSide n^ℓ ≤ K n + 1) →
      Tendsto (fun n => logSide n^r * ∫ ω, windTail s n (K n) ω ∂law 3 s)
        atTop (𝓝 0) := by
  filter_upwards [rank_winding_log_bound] with s h
  intro r
  obtain ⟨ℓ,z,t,b⟩ := h r
  refine ⟨ℓ,fun K m => squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (pow_nonneg (logSide_nn n) r)
      (integral_nonneg fun ω => (windTail_bounds s n (K n) ω).1)) ?_ t⟩
  exact (b.and m).mono fun n u => u.1 _ u.2


end PD3
