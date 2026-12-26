module

public import PD3.Reflection
public import PD3.SpatialLaw
public import Mathlib.Probability.IdentDistrib

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Axis
open ProbabilityTheory
set_option synthInstance.maxSize 512
variable {s : ℝ} {n k t r : ℕ} {ω : Ω} {d : Fin 3}

theorem remap_integral (hs : 0 < s) (n : ℕ) (q : Bond3 → Bond3)
    (iq : Injective q) (hq : ∀ e ∈ bonds 3 n, q e ∈ bonds 3 n)
    (F G : List Bond3 → ℝ)
    (h : ∀ w, (∀ e ∈ w, e ∈ bonds 3 n) → F (w.map q) = G w)
    (f : Integrable (fun ω => F (history s n ω)) (law 3 s))
    (g : Integrable (fun ω => G (history s n ω)) (law 3 s)) :
    (∫ ω, F (history s n ω) ∂law 3 s) = ∫ ω, G (history s n ω) ∂law 3 s := by
  have d : Pairwise (Disjoint on block s n) := by
    intro a b z
    exact Set.disjoint_left.mpr fun _ r t => z (r.symm.trans t)
  have a := hasSum_integral_iUnion (block_measurable s n) d f.integrableOn
  have b := hasSum_integral_iUnion (block_measurable s n) d g.integrableOn
  have all : (⋃ k, block s n k) = Set.univ := by ext; simp [block]
  rw [all,setIntegral_univ] at a b
  refine a.unique (b.congr_fun fun k => ?_)
  rw [(block_integral hs n k G).2,(block_integral hs n k F).2]
  have z (w) (hw : w ∈ words (bonds 3 n) k) : w.map q ∈ words (bonds 3 n) k := by
    refine mem_words.mpr ⟨by simp [(mem_words.mp hw).1],?_⟩
    intro e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    exact hq _ ((mem_words.mp hw).2 u hu)
  rw [← sum_reindex _ _ (List.map_injective_iff.mpr iq) z F]
  congr 1
  exact sum_congr rfl (fun w hw => h w (mem_words.mp hw).2)

theorem remap_law {Y : Type*} [MeasurableSpace Y] (hs : 0 < s) (n : ℕ)
    (q : Bond3 → Bond3) (iq : Injective q) (hq : ∀ e ∈ bonds 3 n, q e ∈ bonds 3 n)
    (F G : List Bond3 → Y)
    (h : ∀ w, (∀ e ∈ w, e ∈ bonds 3 n) → F (w.map q) = G w) :
    IdentDistrib (fun ω => F (history s n ω)) (fun ω => G (history s n ω)) (law 3 s) (law 3 s) := by
  have f := history_measurable s n F
  have g := history_measurable s n G
  refine ⟨f.aemeasurable,g.aemeasurable,?_⟩
  ext S hs'
  rw [Measure.map_apply f hs',Measure.map_apply g hs']
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let A (H : List Bond3 → Y) := (fun ω => H (history s n ω)) ⁻¹' S
  have u (H : List Bond3 → Y) : MeasurableSet (A H) := history_measurable s n H hs'
  let v (H : List Bond3 → Y) := fun w => if H w ∈ S then (1:ℝ) else 0
  have j (H : List Bond3 → Y) : Integrable (fun ω => v H (history s n ω)) (law 3 s) :=
    (integrable_const (1:ℝ)).indicator (u H)
  have a := remap_integral hs n q iq hq (v F) (v G)
    (by intro w hw; simp only [v,h w hw]) (j F) (j G)
  change (∫ ω, (A F).indicator (fun _ => (1:ℝ)) ω ∂law 3 s) =
    (∫ ω, (A G).indicator (fun _ => (1:ℝ)) ω ∂law 3 s) at a
  rw [integral_indicator (u F),integral_indicator (u G),setIntegral_const,
    setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at a
  exact a

end Axis

end PD3
