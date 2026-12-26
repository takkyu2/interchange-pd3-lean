module

public import PD3.TailSide

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Gap.Wind
variable {s : ℝ} {n K k : ℕ}

theorem windTail_mean (hs : 0 < s) (n K : ℕ) :
    (∫ ω, windTail s n K ω ∂law 3 s) ≤
      ∫ ω, shortEnergy s n (volumeN n / (K+1)) ω ∂law 3 s := by
  have I := windTail_moments hs n K 1
  simp only [pow_one] at I
  exact integral_mono I (short_int hs _ _) (windTail_short s n K)

/-- The tail starts at index K in zero-based numbering. The estimate
is simultaneous over all such cutoffs and allows K above the volume. -/
theorem rank_winding_powers :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k → ∃ z : ℕ → ℝ, PowerDecay z ∧
      ∀ᶠ n in atTop, ∀ K : ℕ, side n ≤ (K+1)^k →
        (∫ ω, windTail s n K ω ∂law 3 s) ≤ z n := by
  filter_upwards [short_winding_powers,eventually_gt_atTop 0] with s v hs
  intro k p
  obtain ⟨z,l,u⟩ := v k p
  refine ⟨z,l,?_⟩
  filter_upwards [u] with n hn
  exact fun K h => (windTail_mean hs n K).trans (hn _ (volume_div_small h))

theorem rank_winding_bound (k : ℕ) (p : 0 < k) :
    ∀ᶠ s : ℝ in atTop, ∃ z : ℕ → ℝ, PowerDecay z ∧
      ∀ᶠ n in atTop, ∀ K : ℕ, side n ≤ (K+1)^k →
        (∫ ω, windTail s n K ω ∂law 3 s) ≤ z n :=
  rank_winding_powers.mono fun _ h => h k p

theorem rank_winding (k : ℕ) (p : 0 < k) :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℕ → ℕ, (∀ᶠ n in atTop, side n ≤ (K n+1)^k) →
      PowerDecay (fun n => ∫ ω, windTail s n (K n) ω ∂law 3 s) := by
  filter_upwards [rank_winding_bound k p] with s h
  obtain ⟨z,u,v⟩ := h
  intro K l
  refine u.mono ?_
  filter_upwards [v,l] with n hn m
  rw [abs_of_nonneg (integral_nonneg fun ω => (windTail_bounds s n (K n) ω).1)]
  exact hn _ m

end PD3
