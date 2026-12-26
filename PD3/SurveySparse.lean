module

public import PD3.SurveyTest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

theorem many_pass {T R : Finset X} {b : ℕ} (hw : D.chosen.card ≤ b)
    (r : face D.i₀ R ⊆ D.P) (k : T ⊆ slice D.i₀ D.hiddenRows) :
    ∃ U ∈ powersetCard (T.card-b) T, ∀ z ∈ face D.i₀ U,
      D.C₀.wiring.hits (face D.i₀ T ∪ face D.i₀ R) (face D.i₀ T \ face D.i₀ R) D.w z := by
  let Q := face D.i₀ T ∪ face D.i₀ R
  let endAt := fun x => D.truePerm.symm (Current.tip D.truePerm D.P x)
  let W := fun x => T.filter (fun y => endAt x ∈ inputs D.truePerm Q (D.i₀,y))
  have a (x) : (W x).card ≤ 1 := by
    refine card_le_one.mpr fun y hy z hz => ?_
    have y' := mem_filter.mp hy
    have z' := mem_filter.mp hz
    exact (Prod.mk.inj (input_unique (mem_union_left _ ((in_face ..).mpr ⟨rfl,y'.1⟩))
      (mem_union_left _ ((in_face ..).mpr ⟨rfl,z'.1⟩)) y'.2 z'.2)).2
  have e : (D.chosen.biUnion W).card ≤ b :=
    (card_biUnion_le_card_mul _ _ 1 (fun x _ => a x)).trans (by simpa using hw)
  obtain ⟨U,c,d⟩ := exists_subset_card_eq ((Nat.sub_le_sub_left e T.card).trans
    (le_card_sdiff ..))
  refine ⟨U,mem_powersetCard.mpr ⟨c.trans sdiff_subset,d⟩,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  have g := mem_sdiff.mp (c hy)
  refine screen_pass (π := D.truePerm) D.choice r ((in_slice ..).mp (k g.1))
    ((in_face ..).mpr ⟨rfl,g.1⟩) ?_
  rintro ⟨x,m,f⟩
  exact g.2 (mem_biUnion.mpr ⟨x,m,mem_filter.mpr ⟨g.1,f⟩⟩)

end Survey
end Gap

end PD3
