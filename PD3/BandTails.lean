module

public import PD3.BandDyadic

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Wind
variable {k i l r J : ℕ} {ρ x y : ℝ}

open Real
variable {ε : ℝ}

/-- Uniform summable dyadic tails for the actual unmarked current, at every polynomial
weight in the scale index. The pin set may be fixed independently of the scale. -/
theorem weighted_tails :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, ∃ q : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, ∀ (l : ℕ) (ρ : ℝ),
      logSide n^q ≤ (2:ℝ)^l → ((2:ℝ)^l)^800 ≤ ρ*V n →
      ρ ∈ Set.Icc 0 1 → ρ^r*sideR n ≤ 1 →
      ∀ W : Finset (Point 3 n), diagonal (world n) ((2^l)^2) ⊆ W → W.card ≤ side n →
      ∀ d : Fin 3, (∑ i ∈ Ico J (lastLevel n+1),
        (i+1:ℝ)^k * average d W s ρ (2^i)) ≤ ε*V n := by

  filter_upwards [all_scales] with s a
  intro k
  obtain ⟨p,b,g⟩ := a
  obtain ⟨q,h⟩ := cap_power k
  refine ⟨max p q,?_⟩
  intro ε e
  have y := div_pos e (by norm_num : (0:ℝ)<28)
  filter_upwards [env_tail k y,eventually_ge_atTop 640000,
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_ge_atTop b)] with J f j hj
  intro r er
  filter_upwards [g r er, h (ε/28) y, last_end,
    logSide_top.eventually (eventually_ge_atTop 1)] with n c z x u
  intro l ρ hl hw t v W w cw d
  have co := z l ((pow_le_pow_right₀ u (le_max_right p q)).trans hl)
  have ca := c l ρ ((pow_le_pow_right₀ u (le_max_left p q)).trans hl) hw t v W w cw
  rw [show ε*V n=(28*(ε/28))*V n by ring]
  apply tail_sum (V_pos n).le k co (f _)
  intro i wi
  obtain ⟨a,a'⟩ := mem_Ico.mp wi
  have hi : i ≤ lastLevel n := by omega
  have y₁ : b ≤ 2^i := le_trans hj (Nat.pow_le_pow_right (by decide) a)
  have y₂ := widths (j.trans a)
  exact ca (i/800) (2^i) y₁ y₂.1 y₂.2
    (le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) hi)) x.1) d

end CurrentBand
end Gap

end PD3
