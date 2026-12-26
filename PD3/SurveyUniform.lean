module

public import PD3.SurveyDepth

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
open Current Canopy Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  (S : Schedule I X) (p : I → Law Bool) {q t m : ℝ}

variable {b : ℕ} (A : Finset X) (x : X) (Z : SampleSpace I X → Finset (I × X))
variable [Nonempty X]

/-- The same exceptional set works for all choices of at most b starts,
including those chosen after the actual gates have been observed. -/
theorem simultaneous_depth (l : List I) {b : ℕ}
    (g : RangeOK B N J) (a : Levels) (room : Room a J k)
    (h : 2 ≤ t) (hj : j ≤ J) (dt : a.δ = 1/t^104)
    (e : ∀ i, S.edge i ∈ G.edges)
    (one : (S.circuit.deck p).OnePoint a (Sparse G B 2))
    (price : priceFactor B * ((B^r:ℕ):ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (hot' : ∀ y, (joint p).prob (fun w => y ∈ hot G (B^r) q S l w) ≤
      ((1/t)^1000)^(6*2^(r+1))) :
    (rateLaw X p (capacity a j)).prob (fun o =>
      ∃ W : Finset (I × X), W.card ≤ b ∧ ¬Frequent G (width B (B^r) j) (width B (B^r) j)
        (blocked C B J (B^r) ((Survey.mk (probe S p A x o) W).cloud G (B^r) q l))) ≤
      depthCost B (B^r) N j ((t^104)^(2*b)) := by
  let fail := fun (o : SampleSpace I X) (W : Finset (I × X)) =>
    ¬Frequent G (width B (B^r) j) (width B (B^r) j)
        (blocked C B J (B^r) ((Survey.mk (probe S p A x o) W).cloud G (B^r) q l))
  have w (o) : ∃ W : Finset (I × X), W.card ≤ b ∧
      ((∃ U : Finset (I × X), U.card ≤ b ∧ fail o U) → fail o W) := by
    by_cases u : ∃ U : Finset (I × X), U.card ≤ b ∧ fail o U
    · obtain ⟨U,c,d⟩ := u
      exact ⟨U,c,fun _ => d⟩
    exact ⟨∅,by simp,fun v => (u v).elim⟩
  choose W hw hW using w
  have u (o) : (survey S p A x W o).chosen.card ≤ b :=
    (card_le_card inter_subset_right).trans (hw o)
  exact ((rateLaw X p (capacity a j)).prob_mono (fun o => hW o)).trans
    (survey_depth C S p A x W l u g a room h hj dt e one price hot')

end Wind
end Gap

end PD3
