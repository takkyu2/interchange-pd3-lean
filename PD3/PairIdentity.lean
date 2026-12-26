module

public import PD3.PhysicalBias

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

/-- Complete two-point limit at fixed large time, derived directly from the
clock law and the moving mass cutoff. Sampling includes coincident sites. -/
theorem pair_exact : ∀ᶠ s : ℝ in atTop, PairLimit s := by
  filter_upwards [eventually_gt_atTop 0,Pulse.scales] with s h v
  obtain ⟨R,ε,t,b,u,h₁,h₂⟩ := v
  exact Pulse.identity h R ε t b u h₁ h₂

theorem pair_and_mass :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      Construction 3 s ∧ 0 < theta 3 s ∧
      Tendsto (pairProb 3 s) atTop (𝓝 (theta 3 s ^ 2 / 2)) ∧
      MassLimit s ∧ NoMiddle s := by
  obtain ⟨a,h,k⟩ := three_dimensions
  obtain ⟨b,_,l⟩ := mass_identification
  obtain ⟨c,m⟩ := eventually_atTop.mp pair_exact
  refine ⟨max a (max b c),h.trans_le (le_max_left ..),?_⟩
  intro s hs
  obtain ⟨x,y,z⟩ := (max_le_iff.mp hs).imp_right max_le_iff.mp
  exact ⟨(k s x).1,(k s x).2.2.1,m s z,l s y⟩

end PD3
