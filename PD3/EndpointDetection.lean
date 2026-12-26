module

public import PD3.DoubleScore

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real Stein Marks Blocks VectorOrder Gap Gap.Wind
variable {θ K c s : ℝ} {v w : R3} {k n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {ρ : Equiv.Perm I} {b : I → R3}


variable {d e : Fin 3} {x : I → ℝ}

theorem Score.gram (y : Score s K) (hs : 0 < s) (p : 0 < theta 3 s)
    (h : Ranked s) (m₀ : MassLimit s) (u : admissible m R)
    (B : BatchSmall (fun q => budgetAvg s R (logRank q)))
    (g : EmpiricalLaw s R) (hk : 0 ≤ K) : GramLimit s K R := by
  obtain ⟨a,b⟩ := y.tests p h u B g
  exact gram_polar hs (a.detect p h m₀ u B g hk) (b.detect p h m₀ u B g hk)

def CrossLimit (s K : ℝ) (R : ℕ → ℕ) :=
  Calibrated s K R (unitVec 0) (unitVec 1)

theorem endpoint_detection :
    ∀ᶠ s : ℝ in atTop, ∃ R m, admissible m R ∧ VectorReorders s R ∧ SnapMix s R ∧
      EmpiricalLaw s R ∧ MixtureLaw s R ∧ BatchSmall (fun q => budgetAvg s R (logRank q)) ∧
      ∀ K : ℝ, 0 ≤ K →
        (RankedEnds s K ↔ Top s K) ∧
        (Top s K ↔ Score s K) ∧
        (Score s K ↔ GramLimit s K R) ∧
        ((RankedEnds s K ∧ WindingLimit s K) ↔ BernConcentration s K ∧ CrossLimit s K R) ∧
        ((RankedEnds s K ∧ WindingLimit s K) ↔ WindingLimit s K ∧
          Match s K (unitVec 0 + unitVec 1)) := by
  obtain ⟨s₀,_,init⟩ := ranked_and_mass
  filter_upwards [mixture_law,scalar_criterion,eventually_ge_atTop s₀,eventually_gt_atTop 0]
    with s y l a hs
  obtain ⟨_,p,h,_,m₀,_⟩ := init s a
  obtain ⟨R,m,u,b,c,g,_,w,B,z⟩ := y
  refine ⟨R,m,u,b,c,g,w,B,?_⟩
  intro K hk
  have r (v : GramLimit s K R) := v.ends p m₀ h w hk
  have f (j : Top s K) := j.score hk p
  have t (i : Score s K) := i.gram hs p h m₀ u B g hk
  have x := (l K hk).1
  have d (i : BernConcentration s K) : Calibrated s K R (unitVec 0) (unitVec 0) :=
    directional hs ((z K).mpr i) _ _ _
  exact ⟨⟨top_of,r ∘ t ∘ f⟩,⟨f,top_of ∘ r ∘ t⟩,⟨t,f ∘ top_of ∘ r⟩,
    ⟨fun ⟨j,i⟩ => ⟨x.mp i,t (f (top_of j)) _ _⟩,
      fun ⟨i,o⟩ => ⟨r (gram_basis hs (d i) o),x.mpr i⟩⟩,
    ⟨fun ⟨j,i⟩ => ⟨i,(top_of j).match_test hk p _⟩,
      fun ⟨i,q⟩ => ⟨r (gram_polar hs (d (x.mp i)) (q.detect p h m₀ u B g hk)),i⟩⟩⟩

end Detect

end PD3
