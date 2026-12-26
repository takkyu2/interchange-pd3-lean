module

public import PD3.JointMeasure
public import PD3.JointTail
public import PD3.SkewClosure

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open scoped ENNReal NNReal BoundedContinuousFunction
namespace Together
open ArcRoot
variable {s K θ : ℝ} {k n m : ℕ}

theorem limit_meas (θ K : ℝ) (k : ℕ) : Measurable (limit θ K k) :=
  (limiting_measurable θ K k).prodMk (phiInf_measurable K)

def finiteLaw (s : ℝ) (k n : ℕ) : ProbabilityMeasure (Record k) :=
  ⟨recordLaw s n k,inferInstance⟩

def infiniteLaw (θ K : ℝ) (k : ℕ) : ProbabilityMeasure (Record k) :=
  ⟨target.map (limit θ K k),
    (Measure.isProbabilityMeasure_map_iff (limit_meas θ K k).aemeasurable).mpr inferInstance⟩

theorem infiniteLaw_bcf (θ K : ℝ) (f : Record k →ᵇ ℝ) :
    (∫ x, f x ∂(infiniteLaw θ K k : Measure (Record k))) =
      ∫ z, f (limit θ K k z) ∂target :=
  integral_map (limit_meas θ K k).aemeasurable f.continuous.aestronglyMeasurable

theorem weak (a : Joint s K) (p : WindingLimit s K) (hs : 0 < s) (hK : 0 ≤ K) (k : ℕ) :
    Tendsto (finiteLaw s k) atTop (𝓝 (infiniteLaw (theta 3 s) K k)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,c⟩ ⟨L,h⟩
  let g := BoundedContinuousFunction.mkOfBound ⟨f,h.continuous⟩ C c
  change Tendsto (fun n => ∫ x, g x ∂recordLaw s n k) atTop
    (𝓝 (∫ x, g x ∂(infiniteLaw (theta 3 s) K k : Measure (Record k))))
  simp_rw [recordLaw_bcf,infiniteLaw_bcf]
  exact lip_limit a p hs hK (g := g) h

theorem simultaneous (h : Conclusions s K) (hs : 0 < s) : Simultaneous s K := by
  intro k g
  have t := weak h.2.2.2.1 h.2.2.2.2.1 hs h.2.1.2.1.le k
  simp_rw [← recordLaw_bcf s _ g,← infiniteLaw_bcf]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t g

theorem complete :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Simultaneous s K ∧ ∀ k, Tendsto (finiteLaw s k) atTop
          (𝓝 (infiniteLaw (theta 3 s) K k)) := by
  obtain ⟨s₀,h,t⟩ := Marks.Coarse.complete_joint
  refine ⟨s₀,h,fun s hs => ?_⟩
  obtain ⟨K,p,u,_⟩ := t s hs
  exact ⟨K,p,u,simultaneous p (h.trans_le hs),
    weak p.2.2.2.1 p.2.2.2.2.1 (h.trans_le hs) p.2.1.2.1.le⟩

end Together

end PD3
