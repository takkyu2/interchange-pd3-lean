module

public import PD3.PDMoment
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open scoped ENNReal

def part (i : ℕ) (u : Sticks) : unitInterval := ⟨pd u i,pd_nonneg ..,pd_unit ..⟩

theorem part_meas (i : ℕ) : Measurable (part i) :=
  (measurable_pd_eval i).subtype_mk

def sizeWeight (i : ℕ) : Measure Sticks :=
  sticks.withDensity (fun u => ENNReal.ofReal (pd u i))

def sizeBias : Measure unitInterval := Measure.sum fun i => (sizeWeight i).map (part i)

theorem sizeWeight_mass (i : ℕ) :
    ((sizeWeight i).map (part i)) Set.univ = ENNReal.ofReal (∫ u, pd u i ∂sticks) := by
  have h : Integrable (fun u => pd u i) sticks := by simpa using pd_integrable i 1
  rw [Measure.map_apply (part_meas _) MeasurableSet.univ,Set.preimage_univ,
    sizeWeight,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ => pd_nonneg ..)]

instance sizeBias_probability : IsProbabilityMeasure sizeBias where
  measure_univ := by
    have h : HasSum (fun i => ∫ u, pd u i ∂sticks) 1 := by
      simpa using pd_means (by decide : 0 < 1)
    rw [sizeBias,Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [sizeWeight_mass]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (fun u => pd_nonneg u i))
      h.summable,h.tsum_eq,ENNReal.ofReal_one]

theorem sizeBias_sum {f : unitInterval → ℝ} (hm : Measurable f) (hi : Integrable f sizeBias) :
    HasSum (fun i => ∫ u, pd u i * f (part i u) ∂sticks) (∫ t, f t ∂sizeBias) := by
  refine (hasSum_integral_measure (μ := fun i => (sizeWeight i).map (part i)) hi).congr_fun ?_
  intro i
  rw [integral_map (part_meas i).aemeasurable hm.aestronglyMeasurable,
    sizeWeight,integral_withDensity_eq_integral_toReal_smul (measurable_pd_eval i).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (pd_nonneg _ _),smul_eq_mul]

theorem sizeBias_moment (k : ℕ) :
    (∫ t, (t:ℝ)^k ∂sizeBias) = 1/((k:ℝ)+1) := by
  have m : Measurable (fun t : unitInterval => (t:ℝ)^k) := by fun_prop
  have h := sizeBias_sum m (unit_integrable m (fun t => bounded_pow t.property _))
  have e := pd_means (Nat.succ_pos k)
  rw [Nat.cast_succ] at e
  refine h.unique (e.congr_fun fun i => integral_congr_ae (Eventually.of_forall fun u => ?_))
  dsimp [part]
  ring

end PD3
