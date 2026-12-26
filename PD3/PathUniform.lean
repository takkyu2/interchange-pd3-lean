module

public import PD3.PathEnvelope

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open scoped BoundedContinuousFunction NNReal
variable {k D : ℕ} {x y : Observation k} {u v : unitInterval} {s K : ℝ}

variable {L : ℝ≥0} {C : ℝ} {φ : Observation k →ᵇ ℝ}

variable {μ : Measure (Observation k)} [IsProbabilityMeasure μ]

theorem osc_int (μ : Measure (Observation k)) [IsProbabilityMeasure μ] (D : ℕ) :
    Integrable (osc D) μ :=
  Integrable.of_bound (osc_continuous _).aestronglyMeasurable 1 (ae_of_all _ fun o =>
    by rw [Real.norm_eq_abs,abs_of_nonneg (osc_unit D o).1]; exact (osc_unit D o).2)

theorem mean_osc_zero (μ : Measure (Observation k)) [IsProbabilityMeasure μ] :
    Tendsto (fun D => ∫ o, osc D o ∂μ) atTop (𝓝 0) := by
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ := μ) (F := fun D => osc D)
      (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ)) (fun D =>
        (osc_int μ D).aestronglyMeasurable) (integrable_const _)
      (fun D => ae_of_all _ fun o => by
        rw [Real.norm_eq_abs,abs_of_nonneg (osc_unit D o).1]; exact (osc_unit D o).2)
      (ae_of_all _ osc_zero))

def capture (D : ℕ) (φ : Observation k →ᵇ ℝ) (p : 0 ≤ C) : Observation k →ᵇ ℝ :=
  (envelope D φ p).compContinuous (mesh k D)

theorem capture_cost (μ : Measure (Observation k)) [IsProbabilityMeasure μ]
    (h : LipschitzWith L φ) (c : (L:ℝ) ≤ C) (b : 2*‖φ‖ ≤ C) (p : 0 ≤ C) (d : 0 < D) :
    dist (∫ o, φ o ∂μ) (∫ o, capture D φ p o ∂μ) ≤ C * ∫ o, osc D o ∂μ := by
  rw [Real.dist_eq,← integral_sub (φ.integrable μ) ((capture D φ p).integrable μ),
    ← integral_const_mul]
  exact (abs_integral_le_integral_abs ..).trans
    (integral_mono ((φ.integrable μ).sub ((capture D φ p).integrable μ)).abs
      ((osc_int μ D).const_mul C) (envelope_bound h c b p d))

theorem capture_limit (μ : Measure (Observation k)) [IsProbabilityMeasure μ]
    (h : LipschitzWith L φ) (c : (L:ℝ) ≤ C) (b : 2*‖φ‖ ≤ C) (p : 0 ≤ C) :
    Tendsto (fun D => ∫ o, capture D φ p o ∂μ) atTop (𝓝 (∫ o, φ o ∂μ)) := by
  have t := (mean_osc_zero μ).const_mul C
  rw [mul_zero] at t
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds hε)] with D d y
  rw [dist_comm]
  exact (capture_cost μ h c b p d).trans_lt y


def bridgeMeasure (θ K : ℝ) (k : ℕ) : Measure (Observation k) :=
  target.map (limiting θ K k)

instance bridge_prob (θ K : ℝ) (k : ℕ) :
    IsProbabilityMeasure (bridgeMeasure θ K k) :=
  (Measure.isProbabilityMeasure_map_iff (limiting_measurable θ K k).aemeasurable).mpr inferInstance

theorem bridge_expect (θ K : ℝ) (φ : Observation k →ᵇ ℝ) :
    (∫ x, φ x ∂bridgeMeasure θ K k) = ∫ z, φ (limiting θ K k z) ∂target :=
  integral_map (limiting_measurable θ K k).aemeasurable φ.continuous.aestronglyMeasurable

theorem FDD.mesh (h : FDD s K) (D : ℕ) (φ : Observation k →ᵇ ℝ) (p : 0 ≤ C) :
    Tendsto (fun n => ∫ o, capture D φ p o ∂observation s n k) atTop
      (𝓝 (∫ o, capture D φ p o ∂bridgeMeasure (theta 3 s) K k)) := by
  rw [bridge_expect]
  exact h k (gridSize k D) (fun j => ((meshIndex k D).symm j).1)
    (fun j => node D ((meshIndex k D).symm j).2.val) (envelope D φ p)

theorem FDD.lip (h : FDD s K) (m : Modulus s) (g : LipschitzWith L φ) :
    Tendsto (fun n => ∫ o, φ o ∂observation s n k) atTop
      (𝓝 (∫ o, φ o ∂bridgeMeasure (theta 3 s) K k)) := by
  let C := (L:ℝ) + 2*‖φ‖ + 1
  have c : (L:ℝ) ≤ C := by unfold C; linarith [norm_nonneg φ]
  have b : 2*‖φ‖ ≤ C := by unfold C; linarith [(NNReal.coe_nonneg L)]
  have p : 0 < C := by unfold C; positivity
  refine approx_limit (capture_limit _ g c b p.le) (fun D => h.mesh D φ p.le) ?_
  intro ε t
  filter_upwards [m k (ε/C) (by positivity),eventually_gt_atTop 0] with D d y
  filter_upwards [d] with n z
  exact (capture_cost _ g c b p.le y).trans_lt ((lt_div_iff₀' p).mp z)

theorem FDD.joint (h : FDD s K) (m : Modulus s) : Joint s K := by
  intro k φ
  let μ (n : ℕ) : ProbabilityMeasure (Observation k) := ⟨observation s n k,inferInstance⟩
  let ν : ProbabilityMeasure (Observation k) := ⟨bridgeMeasure (theta 3 s) K k,inferInstance⟩
  have t : Tendsto μ atTop (𝓝 ν) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f ⟨C,c⟩ ⟨L,g⟩
    exact h.lip (φ := BoundedContinuousFunction.mkOfBound ⟨f,g.continuous⟩ C c) m g
  simp_rw [← observation_bcf s _ φ,← bridge_expect]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t φ

theorem uniform_equivalence : ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, 0 ≤ K →
    (Joint s K ↔ RankedEnds s K) := by
  filter_upwards [grid_equivalence,endpoint_modulus] with s g d K h
  exact ⟨Joint.rankedEnds,fun y => ((g K h).mp y).joint (d K h y)⟩

end ArcRoot

end PD3
