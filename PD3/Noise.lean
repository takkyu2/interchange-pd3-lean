module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.SpecificCodomains.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Canonical Gaussian coordinate process and its dyadic path realization. -/

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory ProbabilityTheory
open ProbabilityTheory.BrownianReal
open scoped NNReal
namespace PD3

abbrev Raw := ℝ≥0 → ℝ
abbrev Noise := C(ℝ, ℝ)

def gauss : Measure Raw :=
  projectiveLimit (α := fun _ => ℝ) projectiveFamily isProjectiveMeasureFamily_projectiveFamily

instance gauss_prob : IsProbabilityMeasure gauss := by unfold gauss; infer_instance

theorem coordinates : IsPreBrownianReal (fun t (w : Raw) => w t) gauss := by
  constructor
  intro I
  exact ⟨I.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

def meshTime (n j : ℕ) : ℝ≥0 := j / 2^n
def place (n : ℕ) (t : ℝ) : ℕ := ⌊t * 2^n⌋₊
def stair (n : ℕ) (w : Raw) (t : ℝ) : ℝ := w (meshTime n (place n t))

/-- The continuous version, extended constantly to negative times.
The default is used only off a full-measure set. -/
def dyadicLimit (w : Raw) (t : ℝ) := limUnder atTop fun n => stair n w t
def smooth (w : Raw) : Noise := ContinuousMap.mkD (dyadicLimit w) 0
def wiener : Measure Noise := gauss.map smooth

end PD3
