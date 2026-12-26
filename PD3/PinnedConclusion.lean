module

public import PD3.PinnedIndependence
public import PD3.LatticeConditional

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

theorem residual_zero (K : ℝ) (p : ℕ → ℝ) :
    ∀ᵐ x ∂(wiener.map (bridge K p)).map residual, ∀ i : ℕ, x i 0 = 0 ∧ x i 1 = 0 := by
  rw [Measure.map_map residual_meas (bridge_meas K p)]
  refine ae_all_iff.mpr fun i => ?_
  have m (u : unitInterval) : Measurable (fun x : All => x i u) :=
    Measurable.of_eval fun d => coord_meas i u d
  refine (ae_map_iff (residual_meas.comp (bridge_meas K p)).aemeasurable
    ((measurableSet_eq_fun (m 0) measurable_const).inter
      (measurableSet_eq_fun (m 1) measurable_const))).mpr ?_
  apply ae_of_all
  intro w
  constructor <;> ext d <;> simp [residual,zero_time]

def AtMass (K : ℝ) (p : ℕ → ℝ) (μ : Measure All) [IsFiniteMeasure μ] : Prop :=
  IndepFun residual endpoints μ ∧ iIndepFun (fun i x => residual x i) μ ∧
  ∀ᵐ w ∂μ.map endpoints,
    condDistrib residual endpoints μ w =
      Measure.infinitePi (fun i => μ.map (fun x => residual x i)) ∧
    Bridges K p (condDistrib residual endpoints μ w) ∧
    ∀ᵐ x ∂condDistrib residual endpoints μ w, ∀ i : ℕ, x i 0 = 0 ∧ x i 1 = 0

def Split (K : ℝ) : Prop :=
  ∀ᵐ p ∂PD1, AtMass K p (condDistrib (paths K) weights target p)

theorem split_given (h : 0 ≤ K) : Split K := by
  unfold Split
  filter_upwards [conditional_gauss h,paths_given K] with p a b
  refine ⟨paths_endpoints a, ranks a, ?_⟩
  filter_upwards [condition_on_endpoints a] with w hw
  rw [hw]
  refine ⟨product_law a,bridge_law a,?_⟩
  rw [b]
  exact residual_zero K p

theorem complete :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Ranked s ∧ RankedEnds s K ∧ NoMiddle s ∧ FiniteWindow s ∧
        Simultaneous s K ∧ GivenLaw (theta 3 s) K ∧ Isotropy.Rate s K ∧ Split K := by
  obtain ⟨s₀,h,t⟩ := Isotropy.complete
  refine ⟨s₀,h,fun s hs => ?_⟩
  obtain ⟨K,c,u,r,w,n,f,y,g,q⟩ := t s hs
  exact ⟨K,c,u,r,w,n,f,y,g,q,split_given c.2.1.2.1.le⟩

end Pinned
end Together

end PD3
