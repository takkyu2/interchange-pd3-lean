module

public import PD3.JointConditional
public import PD3.SkewReversal
public import PD3.AxisWord
public import Mathlib.Probability.ConditionalProbability

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

namespace Isotropy

variable {s K : ℝ} {k : ℕ} {d e : Fin 3}
abbrev Map3 := Loc → Loc

theorem test_limit (hs : 0 < s) (g : Map3 →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (box s (2*n) ω) ∂law 3 s) atTop
      (𝓝 (∫ ω, g (lattice s ω) ∂law 3 s)) := by
  have mb (n) : Measurable (box s n : Ω → Map3) :=
    Measurable.of_eval (measurable_box s n)
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp (mb (2*n))).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _) ?_
  filter_upwards [(construction (by decide : 3 ≤ 4) s hs).2.2] with ω h
  apply g.continuous.continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro x
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N,a⟩ := eventually_atTop.mp (h.2 x 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (a (2*n) (by omega)).symm

def conjugate (u π : Map3) := u ∘ π ∘ u

theorem conjugate_continuous (u : Map3) : Continuous (conjugate u) := by
  apply continuous_pi
  intro x
  exact (continuous_of_discreteTopology (f := u)).comp (continuous_apply (u x))

def Invariant (s : ℝ) (u : Map3) :=
  IdentDistrib (lattice s) (fun ω => conjugate u (lattice s ω)) (law 3 s) (law 3 s)

theorem inherit_law (hs : 0 < s) (u : Map3)
    (h : ∀ n : ℕ, IdentDistrib (box s (2*n))
      (fun ω => conjugate u (box s (2*n) ω)) (law 3 s) (law 3 s)) : Invariant s u := by
  have ma : Measurable (lattice s : Ω → Map3) :=
    Measurable.of_eval (measurable_lattice s)
  have v := conjugate_continuous u
  have mb : Measurable (fun ω : Ω => conjugate u (lattice s ω)) := v.measurable.comp ma
  refine ⟨ma.aemeasurable, mb.aemeasurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map ma.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map mb.aemeasurable f.continuous.aestronglyMeasurable]
  let g := f.compContinuous ⟨conjugate u,v⟩
  exact tendsto_nhds_unique ((test_limit hs f).congr' (Eventually.of_forall
    fun n => ((h n).comp f.continuous.measurable).integral_eq)) (test_limit hs g)

theorem rotation (hs : 0 < s) (d : Fin 3) : Invariant s (Axis.rot d) :=
  inherit_law hs _ fun n => Axis.clock_iso hs (2*n) d (fun π _ => π)

theorem odd_mirror (n : ℕ) : Pin.oneMirror (2*n) = Pin.oneNeg := by
  have e : lo (2*n) + hi (2*n) = 0 := by unfold hi lo; omega
  ext x i
  simp [Pin.oneMirror,e,Pin.oneNeg]

theorem reflection (hs : 0 < s) : Invariant s Pin.oneNeg := by
  apply inherit_law hs
  intro n
  rw [← odd_mirror n]
  change IdentDistrib (fun ω => box s (2*n) ω) _ (law 3 s) (law 3 s)
  simp_rw [box_word]
  refine Axis.remap_law hs (2*n) _ (Pin.mirrored_inj _) (Pin.mirrored_mem _)
    (execute (2*n)) (fun w => conjugate (Pin.oneMirror (2*n)) (execute (2*n) w)) ?_
  intro w hw
  funext x
  have e := (Pin.mirrored_word hw (Pin.oneMirror (2*n) x)).1
  rw [Pin.double_mirror _ _] at e
  exact e

variable {u : Map3}

theorem transformed (i : Involutive u) (z : u 0 = 0) (π : Map3) (k : ℕ) :
    (conjugate u π)^[k] 0 = u (π^[k] 0) := by
  have e : Semiconj u π (conjugate u π) := fun x => by simp [conjugate,i x]
  simpa only [z] using ((e.iterate_right k) 0).symm

theorem Invariant.test (a : Invariant s u) (i : Involutive u) (z : u 0 = 0)
    (F : Loc → ℝ) (k : ℕ) :
    (∫ ω in infiniteOrigin s, F ((lattice s ω)^[k] 0) ∂law 3 s) =
      ∫ ω in infiniteOrigin s, F (u ((lattice s ω)^[k] 0)) ∂law 3 s := by
  have m (n : ℕ) : Measurable (fun π : Map3 => π^[n] 0) :=
    measurable_iterate (π := id) (fun x => measurable_pi_apply x) _ _
  let T := {π : Map3 | InfiniteAt π 0}
  have b : MeasurableSet T := (Measurable.forall fun j =>
    ((m (j+1)).eq_const 0).not).setOf
  have he (π : Map3) : conjugate u π ∈ T ↔ π ∈ T := by
    have h (x : Loc) : u x = 0 ↔ x = 0 := by
      exact ⟨fun h => i.injective (h.trans z.symm),fun e => e.symm ▸ z⟩
    simp only [T,Set.mem_ofPred,InfiniteAt,transformed i z,ne_eq,h]
  let f := T.indicator fun π : Map3 => F (π^[k] 0)
  have g : Measurable f := ((measurable_of_countable F).comp (m k)).indicator b
  have t := (IdentDistrib.comp a g).integral_eq
  rw [← integral_indicator (infiniteOrigin_meas s), ← integral_indicator (infiniteOrigin_meas s)]
  refine t.trans ?_
  exact integral_congr_ae (ae_of_all _ fun ω => by
    simp only [comp_apply,f,Set.indicator,he,transformed i z]; rfl)

end Isotropy

end PD3
