module

public import PD3.TierCut

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real Toth34.Grid
namespace Gap.Wind
open Canopy
variable {f g : ℕ → ℝ} {B W k n r : ℕ} {s d : ℝ}

/-- A single lower time threshold works for any requested
polylogarithmic gain, at the cost of shrinking the length window
by another (fixed) logarithmic power. -/
theorem log_return :
    ∀ᶠ s : ℝ in atTop, ∀ f : ℕ → ℝ, Polylog f →
      ∃ (ℓ : ℕ) (a : ℕ → ℕ) (c e : ℕ → ℝ),
        subSide (fun n => 2*a n + 1) ∧ Tendsto (fun n => f n * c n) atTop (𝓝 0) ∧
        Rapid e ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧ 0 ≤ e n ∧
          ∀ M : ℕ, M * logSide n^ℓ ≤ V n → ReturnTest s n (a n) M (c n) (e n) := by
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
    rapid_depth B (B^P.n) (t^103) (Eventually.of_forall lo),?_⟩
  filter_upwards [level_ok b P.a,eventually_ge_atTop (B^P.n),tier_fits b P.a P.n k,u]
    with n g rad e j
  have tp : 0 < t := by linarith [cost.1]
  refine ⟨sqrt_nonneg _,by unfold depthCost; positivity,?_⟩
  intro M h x m H hH hu
  exact physical_initial g.1 P g.2 dt cost hs (rad.trans (Nat.le_add_right n 3))
    e.1 e.2 le_rfl (j M h).1 (j M h).2 hH hu

end Gap.Wind

end PD3
