module

public import PD3.SkewUpper
public import PD3.RankedLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {D J : Finset I} {M t z m K θ : ℝ} {f : I → ℝ}

open Gap Gap.Wind Pin Pulse TraceArc MarkedCurrent PD3.Dyadic VectorOrder
variable {s ρ : ℝ} {n r k Q q₀ : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {P : Finset (Point 3 n)} {x : I → Point 3 n} {c : Bool}

open Gap.Conduct MeshLift
variable {L : ℝ}

open Gap.Sync.Price
variable {H Y : Ω → ℝ}

theorem mean_slant (hs : 0 < s) (n : ℕ) (m : ℝ) :
    momentAt s n true m 0 1 = 2*Pin.mean s (m/V n) n 0 := by
  simp only [momentAt,pow_zero,one_mul,pow_one,observed_diag,skew_average hs]

theorem slant_concentration :
    ∀ᶠ s : ℝ in atTop, ∀ K, Physical s K → BernSkew s (2*K) := by
  filter_upwards [Gap.Sync.Panel.pin_mean_limit,score_concentration,projected_limited,
    eventually_gt_atTop 0] with s y c v hs K h
  obtain ⟨K',q,_,_,w,d,_⟩ := y
  obtain rfl := Gap.Sync.Panel.physical_unique d h
  filter_upwards [eventually_ge_atTop 2,w.narrow,v K' d] with i b e a
  have t := c d.1 true (2*K') i b a (by simp only [mean_slant hs]; exact e.const_mul 2)
  exact t

theorem physical_joint :
    ∀ᶠ s : ℝ in atTop, ∀ K, Physical s K → Conclusions s K := by
  filter_upwards [slant_concentration,skew_only] with s g h K p
  exact (h K p).mpr (g K p)

theorem complete_joint :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Ranked s ∧ RankedEnds s K ∧ NoMiddle s ∧ BernConcentration s K ∧ BernSkew s (2*K) := by
  obtain ⟨s₀,p,v⟩ := complete_scalar
  obtain ⟨s₁,u⟩ := eventually_atTop.1 (physical_joint.and slant_concentration)
  refine ⟨max s₀ s₁,p.trans_le (le_max_left ..),fun s hs => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp hs
  obtain ⟨_,r,_,_,d,K,h,i,_,_,_,_,y,_⟩ := v s a
  have z := (u s b).1 K h
  exact ⟨K,z,i,r,z.2.2.2.1.rankedEnds,d,y,(u s b).2 K h⟩

theorem strong : StrongTheorem := by
  obtain ⟨s₀,p,v⟩ := complete_joint
  refine ⟨s₀,p,fun s hs => ?_⟩
  obtain ⟨K,h,_⟩ := v s hs
  exact ⟨K,h⟩

end Coarse
end Marks

end PD3
