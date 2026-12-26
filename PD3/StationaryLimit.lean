module

public import PD3.Stationary
public import Mathlib.Probability.Process.FiniteDimensionalLaws

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open ProbabilityTheory
variable {s : ℝ}

def orbitPath (s : ℝ) (ω : Ω) (k : ℕ) := (lattice s ω)^[k] 0

def after (s : ℝ) (j : ℕ) (ω : Ω) := shiftedTrace j (orbitPath s ω)

theorem after_meas (s : ℝ) (j : ℕ) : Measurable (after s j) := by
  refine Measurable.of_eval fun k => ?_
  exact (measurable_iterate (measurable_lattice s) 0 (j+k)).sub
    (measurable_iterate (measurable_lattice s) 0 j)

theorem after_zero (s : ℝ) : after s 0 = orbitPath s :=
  funext fun _ => shifted_zero rfl

theorem finite_times (hs : 0 < s) (j : ℕ) (I : Finset ℕ) :
    ∀ᵐ ω ∂law 3 s, ∀ᶠ n : ℕ in atTop,
      I.restrict (shiftedTrace j (S s n ω 0)) = I.restrict (after s j ω) := by
  filter_upwards [ae_all_iff.mpr (lattice_path hs)] with ω hω
  have a := I.eventually_all.mpr fun i _ => hω (j+i)
  filter_upwards [hω j,a] with n hj hi
  funext k
  simp only [Finset.restrict,after,shiftedTrace,orbitPath,hj,hi k k.property]

theorem trace_bounded (s : ℝ) (n r : ℕ) (F : (ℕ → Loc) → ℝ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    Integrable (fun ω => F (shiftedTrace r (S s n ω 0))) (law 3 s) := by
  have m : Measurable (fun ω => F (shiftedTrace r (S s n ω 0))) :=
    measurable_obs s n (fun _ p l => F (shiftedTrace r
      (fun k => ∑ i ∈ range k, l (p^[i] 0))))
  exact (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable
    (Eventually.of_forall fun _ => hF _)

theorem after_test (hs : 0 < s) (j : ℕ) (I : Finset ℕ) (G : (I → Loc) → ℝ)
    (hG : ∀ z, ‖G z‖ ≤ 1) :
    (∫ ω in infiniteOrigin s, G (I.restrict (after s j ω)) ∂law 3 s) =
      ∫ ω in infiniteOrigin s, G (I.restrict (after s 0 ω)) ∂law 3 s := by
  let F := fun x : ℕ → Loc => G (I.restrict x)
  have h (n r) := trace_bounded s n r F (fun _ => hG _)
  have a (r) :
      Tendsto (fun n => ∫ ω in surviving s n (Nat.sqrt n),
        F (shiftedTrace r (S s n ω 0)) ∂law 3 s) atTop
        (𝓝 (∫ ω in infiniteOrigin s, F (after s r ω) ∂law 3 s)) := by
    simp_rw [← integral_indicator (surviving_meas s _ _),← integral_indicator (infiniteOrigin_meas s)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun n =>
      ((h n r).indicator (surviving_meas s n _)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      exact Eventually.of_forall fun ω => by
        rw [Set.indicator]; split
        · exact hG _
        simp
    filter_upwards [detection hs sqrt_cut sqrt_diverges,finite_times hs r I] with ω ha he
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha,he] with n hn hn'
    simp only [Set.indicator,F,hn,hn']
  exact tendsto_nhds_unique ((a j).congr' (Eventually.of_forall fun n =>
    shift_integral hs n _ j F (h n))) (a 0)

/-- Strict stationarity of all forward increments, restricted to infinite cycles.
The restricted measure need not be normalized. -/
theorem stationary_infinite (hs : 0 < s) (j : ℕ) :
    ((law 3 s).restrict (infiniteOrigin s)).map (after s j) =
      ((law 3 s).restrict (infiniteOrigin s)).map (orbitPath s) := by
  rw [← after_zero]
  let μ := (law 3 s).restrict (infiniteOrigin s)
  apply (map_eq_iff_forall_finset_map_restrict_eq (P := μ)
    (X := fun i ω => after s j ω i) (Y := fun i ω => after s 0 ω i)
    (after_meas s j).aemeasurable (after_meas s 0).aemeasurable).mpr
  intro I
  refine Measure.ext fun A hA => ?_
  have m (r) : Measurable (fun ω => I.restrict (after s r ω)) :=
    (I.measurable_restrict (X := fun _ => Loc)).comp (after_meas s r)
  rw [Measure.map_apply (m j) hA,Measure.map_apply (m 0) hA,
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← Measure.real_def,← Measure.real_def,← integral_indicator_one (hA.preimage (m j)),
    ← integral_indicator_one (hA.preimage (m 0))]
  have e := after_test hs j I (A.indicator 1) (fun z => by rw [Set.indicator]; split <;> simp)
  simpa only [Set.indicator,Set.mem_preimage,Pi.one_apply,μ] using e

theorem stationary_test (hs : 0 < s) (j : ℕ) {F : (ℕ → Loc) → ℝ}
    (m : Measurable F) :
    (∫ ω in infiniteOrigin s, F (after s j ω) ∂law 3 s) =
      ∫ ω in infiniteOrigin s, F (orbitPath s ω) ∂law 3 s := by
  have h := after_meas s 0
  rw [after_zero] at h
  rw [← integral_map (after_meas s j).aemeasurable m.aestronglyMeasurable,
    stationary_infinite hs,integral_map h.aemeasurable m.aestronglyMeasurable]

theorem raw_increment (hs : 0 < s) (j k : ℕ) :
    (∫ ω in infiniteOrigin s, (latticeDisplacement s (j+k) ω -
        latticeDisplacement s j ω)^2 ∂law 3 s) = rawSecond s k := by
  have h := stationary_test hs j (F := fun x => (x k 0 : ℝ)^2)
    ((measurable_of_countable (fun y : Loc => (y 0:ℝ)^2)).comp (measurable_pi_apply k))
  simp only [after,shiftedTrace,Pi.sub_apply,Int.cast_sub] at h
  exact h

end PD3
