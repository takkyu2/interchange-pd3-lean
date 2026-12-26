module

public import PD3.WindCount

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Grid
namespace Gap.Wind
open PD3.Dyadic MarkedCurrent Pin Pulse
variable {s : ℝ} {n t i M : ℕ} {ω : Ω} {x : Point 3 n}
theorem band_price {L : ℝ}
    (q : ∀ (x : Point 3 n) (M : ℕ), 0 < M →
      V n * (spatialLaw s n).E (jointExit x M) ≤ M * L) :
    (spatialLaw s n).E totalBands ≤ ((scales n:ℝ)+1)*(2*L) := by
  have z (x : Point 3 n) (i : ℕ) :
      (spatialLaw s n).E (fun σ => jointExit x (2^(i+1)) σ / (2:ℝ)^i) ≤ 2*L / V n := by
    simp only [div_eq_mul_inv,Law.mul_const]
    have h := q x (2^(i+1)) (by positivity)
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ)] at h
    rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (V_pos n)]
    linarith only [h]
  unfold totalBands bands
  rw [Law.sum]
  refine (sum_le_sum (fun x _ => ?_ : ∀ x ∈ (univ : Finset (Point 3 n)),
    (spatialLaw s n).E (fun σ => ∑ i ∈ range (scales n+1), jointExit x (2^(i+1)) σ / (2:ℝ)^i) ≤
      ∑ _ ∈ range (scales n+1), 2*L/V n)).trans_eq ?_
  · rw [Law.sum]
    exact sum_le_sum fun i _ => z x i
  rw [sum_const,nsmul_eq_mul,card_univ,show (Fintype.card (Point 3 n):ℝ) = V n from vol_eq n,
    sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,← mul_div_assoc,
    mul_div_cancel₀ _ (V_pos n).ne']

theorem band_comparison (w : logSide n ^ 2 ≤ rangeStep n) :
    (∫ ω, windCount s n ω ∂law 3 s) ≤
      (spatialLaw s n).E totalBands + V n * ∫ ω, largeLeg s n ω ∂law 3 s := by
  rw [spatial_E,← integral_const_mul,← integral_add (state_integrable ..)
    ((large_int s n).const_mul _)]
  refine integral_mono (windCount_int ..) ((state_integrable ..).add
    ((large_int s n).const_mul _)) fun ω => ?_
  rcases le_or_gt (peak s n 0 ω) (logSide n ^ 2) with h|h
  · exact (count_price (h.trans w)).trans
      (le_add_of_nonneg_right (mul_nonneg (V_pos _).le (large_nn ..)))
  rw [largeLeg,ind_true h,mul_one]
  exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => bands_nn ..) (windCount_bounds ..).2

end Gap.Wind

open Gap.Wind PD3.Dyadic

/-- First-coordinate nonzero-winding cycles, including cycles of all lengths. -/
theorem winding_count_slow :
    ∀ᶠ s : ℝ in atTop, Polylog (fun n => ∫ ω, windCount s n ω ∂law 3 s) := by
  filter_upwards [slab_return,eventually_gt_atTop 0] with s h hs
  obtain ⟨k,c⟩ := h
  refine (((scales_small.add (slow_const 1)).mul ((slow_const 2).mul (slow_log.pow k))).add
    ((rare_leg hs).prod mod_volume).small).mono ?_
  filter_upwards [readable,c] with n w v
  rw [abs_of_nonneg (integral_nonneg fun _ => (windCount_bounds ..).1)]
  exact (band_comparison w).trans (add_le_add (band_price v) le_rfl)


end PD3
