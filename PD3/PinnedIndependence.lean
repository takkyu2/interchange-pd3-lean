module

public import PD3.PinnedGaussian

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

namespace Together
namespace Pinned

variable {s θ K : ℝ} {p : ℕ → ℝ} {μ : Measure All}

variable {A B C : Type} [mB : MeasurableSpace B] [mC : MeasurableSpace C]

theorem comap_iff {X : A → B} {Y : A → C}
    (h : ∀ m : MeasurableSpace A, @Measurable A B m mB X ↔ @Measurable A C m mC Y) :
    mB.comap X = mC.comap Y := by
  simp only [measurable_iff_comap_le] at h
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem single_comap (f : A → Trajectory) :
    MeasurableSpace.comap f inferInstance =
      MeasurableSpace.comap (fun x (t : unitInterval × Fin 3) => f x t.1 t.2) inferInstance := by
  apply comap_iff
  intro m
  simp only [ContinuousMap.measurable_iff_eval, measurable_pi_iff, Prod.forall]

theorem all_comap (f : A → All) :
    MeasurableSpace.comap f inferInstance =
      MeasurableSpace.comap (fun x (t : Index) => f x t.1 t.2.1 t.2.2) inferInstance := by
  apply comap_iff
  intro m
  simp only [measurable_pi_iff, ContinuousMap.measurable_iff_eval, Prod.forall]

theorem final_comap (f : A → ℕ → R3) :
    MeasurableSpace.comap f inferInstance =
      MeasurableSpace.comap (fun x (t : EndIndex) => f x t.1 t.2) inferInstance := by
  apply comap_iff
  intro m
  simp only [measurable_pi_iff, Prod.forall]

theorem ranks (a : Centered K p μ) : iIndepFun (fun i x => residual x i) μ := by
  rw [iIndepFun_iff_iIndep]
  simp_rw [single_comap]
  exact rank_independence a

theorem paths_endpoints (a : Centered K p μ) : IndepFun residual endpoints μ := by
  rw [IndepFun_iff_Indep, all_comap, final_comap]
  exact end_independence a

theorem condition_on_endpoints [IsFiniteMeasure μ] (a : Centered K p μ) :
    ∀ᵐ w ∂μ.map endpoints, condDistrib residual endpoints μ w = μ.map residual := by
  have h := (paths_endpoints a).symm.map_prod_eq_prod_map_map
    endpoints_meas.aemeasurable residual_meas.aemeasurable
  rw [← Measure.compProd_const] at h
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    endpoints_meas residual_meas h

theorem product_law (a : Centered K p μ) :
    μ.map residual = Measure.infinitePi fun i => μ.map (fun x => residual x i) :=
  (ranks a).map_fun_eq_infinitePi_map₀ residual_meas.aemeasurable

theorem conditional_product [IsFiniteMeasure μ] (a : Centered K p μ) :
    ∀ᵐ w ∂μ.map endpoints, condDistrib residual endpoints μ w =
      Measure.infinitePi fun i => μ.map (fun x => residual x i) :=
  (condition_on_endpoints a).mono fun _ h => h.trans (product_law a)

theorem mapped_gaussian (a : Centered K p μ) :
    IsGaussianProcess process (μ.map residual) := by
  constructor
  intro I
  have m : Measurable (fun x : All => I.restrict (fun t => process t x)) :=
    Measurable.of_eval fun _ => coord_meas ..
  refine ⟨m.aemeasurable,?_⟩
  rw [Measure.map_map m residual_meas]
  exact ((value_law a.1).hasGaussianLaw I).isGaussian_map

def Bridges (K : ℝ) (p : ℕ → ℝ) (ν : Measure All) : Prop :=
  IsGaussianProcess process ν ∧
  (∀ i u d, (∫ x, coord i u d x ∂ν) = 0) ∧
  (∀ i j u v d e, covariance (coord i u d) (coord j v e) ν =
    if i = j ∧ d = e then K * p i * (min (u:ℝ) (v:ℝ) - (u:ℝ)*v) else 0) ∧
  iIndepFun (fun i (x : All) => x i) ν

theorem bridge_law (a : Centered K p μ) : Bridges K p (μ.map residual) := by
  have g := mapped_gaussian a
  have := g.isProbabilityMeasure
  refine ⟨g,?_,?_,?_⟩
  · intro i u d
    rw [integral_map residual_meas.aemeasurable (coord_meas i u d).aestronglyMeasurable]
    exact value_mean a i u d
  · intro i j u v d e
    rw [covariance_map (coord_meas i u d).aestronglyMeasurable
      (coord_meas j v e).aestronglyMeasurable residual_meas.aemeasurable]
    exact pin_cov a i j u v d e
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    change (μ.map residual).map id = _
    simp_rw [Measure.map_id,Measure.map_map (measurable_pi_apply _) residual_meas]
    exact product_law a

end Pinned
end Together

end PD3
