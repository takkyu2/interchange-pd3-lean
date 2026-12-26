module

public import PD3.JointFinal
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.Prod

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

def weights (z : Sticks × Noise) := pd z.1

theorem weights_meas : Measurable weights := pd_measurable.comp measurable_fst

theorem weights_law : target.map weights = PD1 := by
  change (sticks.prod wiener).map (pd ∘ Prod.fst) = _
  rw [← Measure.map_map pd_measurable measurable_fst,measurePreserving_fst.map_eq]
  rfl

def components (z : Sticks × Noise) := (weights z,z.2)

theorem components_meas : Measurable components := weights_meas.prodMk measurable_snd

theorem components_law : target.map components = PD1.prod wiener := by
  have e := Measure.map_prod_map sticks wiener pd_measurable measurable_id
  rw [Measure.map_id] at e
  exact e.symm

variable {E : Type} [MeasurableSpace E] {F : (ℕ → ℝ) × Noise → E}

def given (F : (ℕ → ℝ) × Noise → E) : Kernel (ℕ → ℝ) E :=
  (Kernel.id ×ₖ Kernel.const (ℕ → ℝ) wiener).map F

instance given_finite (F : (ℕ → ℝ) × Noise → E) : IsFiniteKernel (given F) := by
  unfold given
  infer_instance

theorem given_eval (h : Measurable F) (p : ℕ → ℝ) :
    given F p = wiener.map (fun w => F (p,w)) := by
  ext a ha
  rw [given,Kernel.map_apply' _ h _ ha,Kernel.id_prod_apply' _ _ (h ha),
    Kernel.const_apply]
  have hp : Measurable (fun w => F (p,w)) := h.comp measurable_prodMk_left
  exact (Measure.map_apply hp ha).symm

theorem disintegrate (h : Measurable F) :
    target.map (fun z => (weights z,F (components z))) = PD1 ⊗ₘ given F := by
  let G (z : (ℕ → ℝ) × Noise) := (z.1,F z)
  have hg : Measurable G := measurable_fst.prodMk h
  change target.map (G ∘ components) = _
  rw [← Measure.map_map hg components_meas,components_law]
  ext A hA
  rw [Measure.map_apply hg hA,Measure.prod_apply (hg hA),Measure.compProd_apply hA]
  apply lintegral_congr
  intro p
  rw [given_eval h]
  have hp : Measurable (fun w => F (p,w)) := h.comp measurable_prodMk_left
  exact (Measure.map_apply hp (measurable_prodMk_left hA)).symm

theorem given_ae [StandardBorelSpace E] [Nonempty E] (h : Measurable F) :
    ∀ᵐ p ∂PD1, condDistrib (F ∘ components) weights target p =
      wiener.map (fun w => F (p,w)) := by
  have d := disintegrate h
  rw [← weights_law] at d
  have e := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable weights_meas
    (h.comp components_meas) d
  rw [weights_law] at e
  exact e.mono fun p hp => hp.trans (given_eval h p)

abbrev All := ℕ → Trajectory

def draw (K : ℝ) (z : (ℕ → ℝ) × Noise) : All := bridge K z.1 z.2

theorem draw_meas (K : ℝ) : Measurable (draw K) := by
  refine Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    Measurable.of_eval fun d => (scalar_continuous K i u d).measurable

def paths (K : ℝ) := draw K ∘ components

theorem paths_given (K : ℝ) :
    ∀ᵐ p ∂PD1, condDistrib (paths K) weights target p = wiener.map (bridge K p) :=
  given_ae (draw_meas K)

def showRecord (θ K : ℝ) (k : ℕ) (z : (ℕ → ℝ) × Noise) : Record k :=
  (fun i => (θ * z.1 i.val, draw K z i.val), ∑' i, (draw K z i 1 0)^2)

theorem showRecord_meas (θ K : ℝ) (k : ℕ) : Measurable (showRecord θ K k) := by
  unfold showRecord
  refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.prodMk ?_ ?_) ?_
  · exact measurable_const.mul ((measurable_pi_apply i.val).comp measurable_fst)
  · exact (measurable_pi_apply i.val).comp (draw_meas K)
  · exact Measurable.tsum (fun i => (scalar_continuous K i 1 0).measurable.pow_const 2)

set_option synthInstance.maxSize 800 in
theorem record_given (θ K : ℝ) (k : ℕ) :
    ∀ᵐ p ∂PD1, condDistrib (limit θ K k) weights target p =
      wiener.map (fun w => showRecord θ K k (p,w)) :=
  given_ae (showRecord_meas θ K k)

end Together

end PD3
