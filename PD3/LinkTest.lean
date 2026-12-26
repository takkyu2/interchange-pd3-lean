module

public import PD3.CrossPhysical

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
variable {f g h : ℕ → ℝ}
open Toth34.Grid Canopy MarkedCurrent
variable {B W n r k : ℕ} {s t d : ℝ}

def LinkTest (s : ℝ) (n a M : ℕ) (c e : ℝ) :=
  ∀ (r x : Point 3 n) (m l : ℕ) (H : State n → ℝ), 0 < m → 0 < l →
    PairTest r x m l H → (∀ σ, H σ ∈ Set.Icc (0:ℝ) 1) →
      (spatialLaw s n).E (linkWeight r x a m l M H) ≤
        4 * (c * (spatialLaw s n).E H + e)

theorem self_link {x : Point 3 n} {m l a M : ℕ} {H : State n → ℝ} (hl : 0 < l) :
    (spatialLaw s n).E (linkWeight x x a m l M H) = 0 := by
  refine (Law.congr _ (g := fun _ => 0) ?_).trans (Law.const _ _)
  intro σ
  have k : ¬linked x x a m l M σ := by
    rintro ⟨i,h,_,e,g⟩
    have : i = 0 := g (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
    omega
  simp [linkWeight,k]

/-- The macroscopic threshold in time works for every power saving. -/
theorem link_powers :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k → ∃ (a : ℕ → ℕ) (c e : ℕ → ℝ),
      subSide (fun n => 2*a n + 1) ∧ PowerDecay c ∧ Rapid e ∧
      ∀ᶠ n in atTop, 0 ≤ c n ∧ 0 ≤ e n ∧
        ∀ M : ℕ, M^k * side n ≤ volumeN n ^ k → LinkTest s n (a n) M (c n) (e n) := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  have z : 8^111 ≤ B := le_max_right ..
  filter_upwards [Gap.adapt b a z] with s h
  obtain ⟨P,t,d,hs,dt,cost⟩ := h
  intro k p
  let W := 20*k
  have w : 20 ≤ W := by unfold W; omega
  have w₀ : 0 < W := by omega
  refine ⟨localCut B W,_,_,gap_room b w P.a,rate_decay b w₀ P.a P.n s d,
    fail_rapid b w₀ P.a (B^P.n) ((t^104)^4),?_⟩
  filter_upwards [level_ok b P.a,eventually_ge_atTop (B^P.n),
    fit_reach b (by omega : 10 ≤ W) P.a P.n,gap_fits b p (le_refl W) P.a P.n]
      with n g rad e f
  have tp : 0 < t := by linarith [cost.1]
  refine ⟨sqrt_nonneg _,by unfold depthCost; positivity,?_⟩
  intro M h src x m l H pm pl hH hu
  by_cases ne : src = x
  · subst src
    rw [self_link pl]
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sqrt_nonneg _)
      (Law.nonneg_E _ fun σ => (hu σ).1)) (by unfold depthCost; positivity))
  have i := f M h
  exact physical_cross g.1 P g.2 dt cost hs (rad.trans (Nat.le_add_right n 3))
    (Nat.div_le_self _ W) e.1 pm pl e.2.1 i.1 i.2 ne hH hu

end Gap.Wind

open Real Toth34.Grid
namespace Gap.Wind
open Canopy
variable {f g : ℕ → ℝ} {B W k n r : ℕ} {s d : ℝ}

/-- A single lower time threshold works for any requested
polylogarithmic gain, at the cost of shrinking the length window
by another (fixed) logarithmic power. -/
theorem log_link :
    ∀ᶠ s : ℝ in atTop, ∀ f : ℕ → ℝ, Polylog f →
      ∃ (ℓ : ℕ) (a : ℕ → ℕ) (c e : ℕ → ℝ),
        subSide (fun n => 2*a n + 1) ∧ Tendsto (fun n => f n * c n) atTop (𝓝 0) ∧
        Rapid e ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧ 0 ≤ e n ∧
          ∀ M : ℕ, M * logSide n^ℓ ≤ V n → LinkTest s n (a n) M (c n) (e n) := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  have z : 8^111 ≤ B := le_max_right ..
  filter_upwards [Gap.adapt b a z] with s h
  obtain ⟨P,t,d,hs,dt,cost⟩ := h
  intro f p
  obtain ⟨k,w⟩ := tier_rate B P.n s d p
  obtain ⟨ℓ,u⟩ := tier_counts B P.n k P.a
  have lo (n : ℕ) : logSide n ^ 2 ≤ (2:ℝ)^tier k n := by
    refine (tests_lower n).trans (pow_le_pow_right₀ (by norm_num) ?_)
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  refine ⟨ℓ,_,_,_,subSide_slow (tier_size B P.n k),w,
    rapid_depth B (B^P.n) ((t^104)^4) (Eventually.of_forall lo),?_⟩
  filter_upwards [level_ok b P.a,eventually_ge_atTop (B^P.n),tier_fits b P.a P.n k,u]
    with n g rad e j
  have tp : 0 < t := by linarith [cost.1]
  refine ⟨sqrt_nonneg _,by unfold depthCost; positivity,?_⟩
  intro M h src x m l H pm pl hH hu
  by_cases ne : src = x
  · subst src
    rw [self_link pl]
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sqrt_nonneg _)
      (Law.nonneg_E _ fun σ => (hu σ).1)) (by unfold depthCost; positivity))
  exact physical_cross g.1 P g.2 dt cost hs (rad.trans (Nat.le_add_right n 3))
    e.1 e.2 pm pl le_rfl (j M h).1 (j M h).2 ne hH hu

end Gap.Wind

end PD3
