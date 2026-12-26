module

public import PD3.PayReturn

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Gap Gap.Wind Pin PD3.Dyadic

/-- The expected winding energy of all cycles up to a polynomial
subvolume cutoff decays by a power of the physical side length.
The side length is n + 3, and the time is fixed before n tends to infinity. -/
theorem short_winding_powers :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k → ∃ z : ℕ → ℝ, PowerDecay z ∧
      ∀ᶠ n in atTop, ∀ M : ℕ, M^k * side n ≤ volumeN n ^ k →
        (∫ ω, shortEnergy s n M ω ∂law 3 s) ≤ z n := by
  filter_upwards [return_powers,simple_moment,eventually_gt_atTop 0] with s u y hs
  intro k p
  obtain ⟨a,c,e,sub,p₀,p₁,z⟩ := u k p
  obtain ⟨r,w⟩ := y
  have j := (shallow_rapid hs sub).power.add ((term_decay hs p₀ p₁ r).prod
    ((slow_const 4).mul scales_small))
  refine ⟨_,j,?_⟩
  filter_upwards [w,z] with n hn v
  intro M hM
  exact compare_short hs (pay_test hs v.1 v.2.1 (v.2.2 M hM) hn)

theorem short_winding_bound (k : ℕ) (p : 0 < k) :
    ∀ᶠ s : ℝ in atTop, ∃ z : ℕ → ℝ, PowerDecay z ∧
      ∀ᶠ n in atTop, ∀ M : ℕ, M^k * side n ≤ volumeN n ^ k →
        (∫ ω, shortEnergy s n M ω ∂law 3 s) ≤ z n :=
  short_winding_powers.mono fun _ h => h k p

theorem short_winding (k : ℕ) (p : 0 < k) :
    ∀ᶠ s : ℝ in atTop, ∀ M : ℕ → ℕ, (∀ᶠ n in atTop, M n ^ k * side n ≤ volumeN n ^ k) →
      PowerDecay (fun n => ∫ ω, shortEnergy s n (M n) ω ∂law 3 s) := by
  filter_upwards [short_winding_bound k p] with s h
  obtain ⟨z,u,v⟩ := h
  intro M l
  refine u.mono ?_
  filter_upwards [v,l] with n hn m
  rw [abs_of_nonneg (integral_nonneg (short_nn s n (M n)))]
  exact hn _ m

theorem square_winding :
    ∀ᶠ s : ℝ in atTop,
      Tendsto (fun n => ∫ ω, shortEnergy s n (side n ^ 2) ω ∂law 3 s) atTop (𝓝 0) := by
  filter_upwards [short_winding 1 (by decide)] with s h
  exact (h (fun n => side n ^ 2) (Eventually.of_forall fun n =>
    by simp only [pow_one,volumeN,← pow_succ]; exact le_rfl)).limit

end PD3
