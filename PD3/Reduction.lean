module

public import PD3.WindowLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

/-! Structural reductions linking ranked endpoints, winding moments, and fixed-width windows. -/

open ProbabilityTheory
variable {s K : ℝ}

theorem RankedEnds.pair (h : RankedEnds s K) : PairLimit s :=
  (h.ranked wiener_probability).pair

theorem RankedEnds.mass (h : RankedEnds s K) (hs : 0 < s) : MassLimit s :=
  (h.ranked wiener_probability).mass hs

theorem RankedEnds.no_middle (h : RankedEnds s K) (hs : 0 < s) : NoMiddle s :=
  (Nm_limit_iff hs).mp (h.mass hs)

theorem upper_of_first
    (h : Tendsto (fun n => ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 (K/2))) :
    MomentUpper s (K/2) 1 := by
  intro b hb
  simp only [pow_one]
  exact h.eventually (gt_mem_nhds hb)

theorem WindingLimit.second (h : WindingLimit s K) (hs : 0 < s) :
    Tendsto (fun n => ∫ ω, Phi s n ω ^ 2 ∂law 3 s) atTop (𝓝 (13*K^2/24)) := by
  have t := h.2.2.2.2.add (h.2.2.2.1.pow 2)
  rw [show 7*K^2/24+(K/2)^2=13*K^2/24 by ring] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  have e := variance_eq_sub
    ((memLp_two_iff_integrable_sq (measurable_Phi s n).aestronglyMeasurable).mpr
      (Phi_moments hs n 2))
  rw [e,sub_add_cancel]
  rfl

theorem WindingLimit.upper (h : WindingLimit s K) (hs : 0 < s) :
    MomentUpper s (13*K^2/24) 2 :=
  fun _ hb => (h.second hs).eventually (gt_mem_nhds hb)

theorem RankedEnds.winding_iff (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K) :
    WindingLimit s K ↔ MomentUpper s (13*K^2/24) 2 :=
  ⟨fun w => w.upper hs,h.winding hs hK⟩

theorem RankedEnds.consequences (h : RankedEnds s K) (hs : 0 < s)
    (hθ : 0 < theta 3 s) (hK : 0 ≤ K) (hu : MomentUpper s (13*K^2/24) 2) :
    PairLimit s ∧ MassLimit s ∧ WindingLimit s K ∧ WindowLimit s K ∧ FiniteWindow s := by
  have t := h.first_moment hs hK hu
  have w := h.window hs hθ hK (upper_of_first t)
  exact ⟨h.pair,h.mass hs,h.winding hs hK hu,w,w.finite t⟩

theorem conclusions_iff (hs : 0 < s) :
    Conclusions s K ↔ Physical s K ∧ Joint s K ∧ MomentUpper s (13*K^2/24) 2 := by
  constructor
  · exact fun h => ⟨h.2.1,h.2.2.2.1,h.2.2.2.2.1.upper hs⟩
  rintro ⟨p,j,u⟩
  obtain ⟨a,b,c,d,_⟩ := j.rankedEnds.consequences hs p.1 p.2.1.le u
  exact ⟨construction (by decide) s hs,p,limit_law p.2.1.le,j,c,a,b,d⟩

theorem strong_iff :
    StrongTheorem ↔ ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Physical s K ∧ Joint s K ∧ MomentUpper s (13*K^2/24) 2 := by
  unfold StrongTheorem
  refine exists_congr fun s₀ => and_congr_right fun hs₀ =>
    forall_congr' fun s => forall_congr' fun hs => exists_congr fun K => conclusions_iff (hs₀.trans_le hs)

end PD3
