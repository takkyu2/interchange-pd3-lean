module

public import PD3.ScatterPolylog

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Gap.Wind MeshLift

theorem winding_slow :
    ∀ᶠ s : ℝ in atTop, Polylog (fun n => ∫ ω, Phi s n ω ∂law 3 s) := by
  filter_upwards [winding_polylog] with s h
  obtain ⟨k,e⟩ := h
  exact (slow_log.pow k).mono (e.mono fun n v => by
    rw [abs_of_nonneg (integral_nonneg (Phi_nonneg s n))]
    exact v)

/-- Every fixed power of the *first moment* is little-o of the side.
Here the power is outside the expectation. -/
theorem winding_subpower :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ,
      Tendsto (fun n => (∫ ω, Phi s n ω ∂law 3 s)^k / (side n:ℝ)) atTop (𝓝 0) := by
  filter_upwards [winding_slow] with s h using fun k => (h.pow k).div_side

theorem shortEnergy_slow :
    ∀ᶠ s : ℝ in atTop, ∀ t : ℕ → ℕ,
      Polylog (fun n => ∫ ω, shortEnergy s n (t n) ω ∂law 3 s) := by
  filter_upwards [winding_slow,eventually_gt_atTop (0:ℝ)] with s h sp
  intro t
  refine h.mono (Eventually.of_forall fun n => ?_)
  have u := Phi_integrable sp n
  have v (ω) : 0 ≤ shortEnergy s n (t n) ω :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (V_pos _).le
  have e (ω) : shortEnergy s n (t n) ω ≤ Phi s n ω :=
    part_le_Phi s n ω (fun C => C.card ≤ t n)
  have i : Integrable (shortEnergy s n (t n)) (law 3 s) :=
    u.mono' (measurable_total s n (fun C => C.card ≤ t n)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (v ω)]; exact e ω)
  rw [abs_of_nonneg (integral_nonneg v)]
  exact integral_mono i u e

end PD3
