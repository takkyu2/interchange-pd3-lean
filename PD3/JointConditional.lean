module

public import PD3.JointGiven

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open scoped ENNReal NNReal BoundedContinuousFunction
namespace Together
open ArcRoot
variable {s K θ : ℝ} {k n m : ℕ}

open ProbabilityTheory
variable {p : ℕ → ℝ}

theorem weights_valid : ∀ᵐ p ∂PD1, (∀ i, 0 ≤ p i) ∧ HasSum p 1 := by
  have a : MeasurableSet {p : ℕ → ℝ | ∀ i, 0 ≤ p i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have b : MeasurableSet {p : ℕ → ℝ | HasSum p 1} := by
    exact measurableSet_tendsto (l := atTop) (𝓝 (1 : ℝ))
      (f := fun S : Finset ℕ => fun p : ℕ → ℝ => ∑ i ∈ S, p i)
      (fun S => Finset.measurable_fun_sum S fun i _ => measurable_pi_apply i)
  exact (ae_map_iff pd_measurable.aemeasurable (a.inter b)).mpr
    (pd_mass.mono fun u hu => ⟨pd_nonneg u, hu⟩)

def coord (i : ℕ) (u : unitInterval) (d : Fin 3) (x : All) := x i u d

def process (a : ℕ × unitInterval × Fin 3) := coord a.1 a.2.1 a.2.2

theorem coord_meas (i : ℕ) (u : unitInterval) (d : Fin 3) :
    Measurable (coord i u d) := by
  exact (measurable_pi_apply d).comp
    (ContinuousMap.measurable_iff_eval.mp (measurable_pi_apply i) u)

theorem bridge_meas (K : ℝ) (p : ℕ → ℝ) : Measurable (bridge K p) :=
  (draw_meas K).comp measurable_prodMk_left

theorem process_law (K : ℝ) (h : ∀ i, 0 ≤ p i) :
    IsGaussianProcess process (wiener.map (bridge K p)) := by
  constructor
  intro I
  have m : Measurable (fun x : All => I.restrict (fun a => process a x)) :=
    Measurable.of_eval fun _ => coord_meas ..
  refine ⟨m.aemeasurable,?_⟩
  rw [Measure.map_map m (bridge_meas K p)]
  exact ((process_gaussian K h).hasGaussianLaw I).isGaussian_map

def Centered (K : ℝ) (p : ℕ → ℝ) (μ : Measure All) : Prop :=
  IsGaussianProcess process μ ∧
  (∀ i u d, (∫ x, coord i u d x ∂μ) = 0) ∧
  (∀ i j u v d e, covariance (coord i u d) (coord j v e) μ = cov K p i j u v d e) ∧
  ∀ᵐ x ∂μ, Tendsto (fun k => ∑ i ∈ range k, x i 1) atTop (𝓝 0)

theorem bridge_gauss (hK : 0 ≤ K) (h : ∀ i, 0 ≤ p i) (hp : HasSum p 1) :
    Centered K p (wiener.map (bridge K p)) := by
  have m := (bridge_meas K p).aemeasurable (μ := wiener)
  refine ⟨process_law K h, ?_, ?_, ?_⟩
  · intro i u d
    rw [integral_map m (coord_meas i u d).aestronglyMeasurable]
    exact coordinate_mean K h i u d
  · intro i j u v d e
    rw [covariance_map (coord_meas i u d).aestronglyMeasurable
      (coord_meas j v e).aestronglyMeasurable m]
    exact coordinate_cov hK h hp i j u v d e
  · have a : MeasurableSet {x : All | Tendsto (fun k => ∑ i ∈ range k, x i 1) atTop (𝓝 0)} :=
      measurableSet_tendsto (l := atTop) (𝓝 (0 : R3))
        (f := fun k => fun x : All => ∑ i ∈ range k, x i 1)
        (fun k => Finset.measurable_fun_sum _ fun i _ => Measurable.of_eval fun d =>
          coord_meas i 1 d)
    exact (ae_map_iff m a).mpr (ae_of_all _ fun w => endpoint_sum K hp w)

theorem conditional_gauss (hK : 0 ≤ K) :
    ∀ᵐ p ∂PD1, Centered K p (condDistrib (paths K) weights target p) := by
  filter_upwards [weights_valid, paths_given K] with p hp h
  rw [h]
  exact bridge_gauss hK hp.1 hp.2

set_option synthInstance.maxSize 800 in
def GivenLaw (θ K : ℝ) : Prop :=
  target.map weights = PD1 ∧
  ∀ᵐ p ∂PD1, Centered K p (condDistrib (paths K) weights target p) ∧
    condDistrib (paths K) weights target p = wiener.map (bridge K p) ∧
    ∀ k, condDistrib (limit θ K k) weights target p =
      wiener.map (fun w => showRecord θ K k (p,w))

set_option synthInstance.maxSize 800 in
theorem given_law (θ : ℝ) (hK : 0 ≤ K) : GivenLaw θ K := by
  refine ⟨weights_law,?_⟩
  filter_upwards [conditional_gauss hK, paths_given K,
    ae_all_iff.mpr (record_given θ K)] with p a b c
  exact ⟨a,b,c⟩

theorem conditional_complete :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Simultaneous s K ∧ GivenLaw (theta 3 s) K := by
  obtain ⟨s₀,h,t⟩ := complete
  refine ⟨s₀,h,fun s hs => ?_⟩
  obtain ⟨K,p,u,a,_⟩ := t s hs
  exact ⟨K,p,u,a,given_law _ p.2.1.2.1.le⟩

end Together

end PD3
