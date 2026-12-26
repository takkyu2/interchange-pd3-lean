module

public import PD3.CloudDepth
public import PD3.FlexibleCover

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
open Canopy Alarm
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {N B J k j r R : ℕ} (Z : Chart 3 N G) {q d s t : ℝ}
  (C : Schedule I X) (p : I → Law Bool)

theorem joint_local {Ω : Type} [Fintype Ω] (μ : Law Ω) (good : Ω → Prop)
    (O H : Ω → Finset X) (h : 2 ≤ t)
    (d : ∀ U, Sparse G B 2 U → U.card ≤ 6*2^j →
      μ.prob (fun w => good w ∧ U ⊆ O w) ≤ (2*(1/t^104))^(U.card-1))
    (f : ∀ U, Sparse G B 2 U →
      μ.prob (fun w => U ⊆ H w) ≤ ((1/t)^1000)^U.card)
    (T : Finset X) (sT : Sparse G B 2 T) (ht : T.card = 6*2^j) :
    μ.prob (fun w => T ⊆ if good w then O w ∪ H w else ∅) ≤ t^103 * ((1/t)^90)^T.card := by
  let Q := fun w => T ∩ O w
  refine le_trans ?_ (joint_price μ good Q H h ?_ f T sT)
  · refine μ.prob_mono fun w v => ?_
    split at v
    · refine ⟨by assumption,fun x hx => ?_⟩
      rcases mem_union.mp (v hx) with a|a
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,a⟩)
      exact mem_union_right _ a
    have r := card_le_card v
    rw [card_empty,ht] at r
    exact False.elim ((not_lt_of_ge r) (by positivity))
  intro U sp
  by_cases c : U ⊆ T
  · exact (μ.prob_mono (fun _ g => ⟨g.1,g.2.trans inter_subset_right⟩)).trans
      (d U sp ((card_le_card c).trans_eq ht))
  have tp : 0 < t := by linarith
  have u : (fun w => good w ∧ U ⊆ Q w) = fun _ => False := by
    ext w
    exact iff_false_intro fun b => c (b.2.trans inter_subset_left)
  rw [u,Law.prob,show (fun _ : Ω => ind False) = fun _ => 0 by simp [ind],Law.const]
  positivity

end Gap

end PD3
