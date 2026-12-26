module

public import PD3.SurveyMerge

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

theorem survey_depth (l : List I) {b : ℕ}
    (capZ : ∀ o, (survey S p A x Z o).chosen.card ≤ b)
    (g : RangeOK B N J) (a : Levels) (room : Room a J k)
    (h : 2 ≤ t) (hj : j ≤ J) (dt : a.δ = 1/t^104)
    (e : ∀ i, S.edge i ∈ G.edges)
    (one : (S.circuit.deck p).OnePoint a (Sparse G B 2))
    (price : priceFactor B * ((B^r:ℕ):ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (hot' : ∀ y, (joint p).prob (fun w => y ∈ hot G (B^r) q S l w) ≤
      ((1/t)^1000)^(6*2^(r+1))) :
    (rateLaw X p (capacity a j)).prob (fun o =>
      ¬Frequent G (width B (B^r) j) (width B (B^r) j)
        (blocked C B J (B^r) ((survey S p A x Z o).cloud G (B^r) q l))) ≤
      depthCost B (B^r) N j ((t^104)^(2*b)) := by
  let μ := rateLaw X p (capacity a j)
  let hotSet (o : SampleSpace I X) := hot G (B^r) q S l o.2
  have bp : 0 < B := by linarith [g.base]
  have tp : 0 < t := by linarith
  have s₀ := C.enough g (by decide) room
  have cap := (mult_bounds a j).2.2.1
  have hv : capacity a j ≤ vol X := by
    linarith only [capacity_half C g room hj,cap,a.N_pos]
  have sz (T) (sT : Sparse G B 2 T) : 2 * Levels.count T.card a.δ ≤ vol X :=
    (mul_le_mul_of_nonneg_left (C.count_bound g sT (le_refl a.δ)) (by norm_num)).trans s₀
  have d := screened_price S p A x Z capZ a _ h dt sz (C.few g (by decide) (by decide) room)
    one cap hv
  apply depth_risk C μ _ g (pow_pos bp r) hj (by positivity) price
  intro T s u
  change μ.prob (fun o => T ⊆ screened S p A x Z o ∪ hotSet o) ≤ _
  apply paired_price μ _ _ h T (one_le_pow₀ (one_le_pow₀ (by linarith : 1 ≤ t)))
  · intro V m
    exact d V (sparse_part s m) (test_capacity a ((card_le_card m).trans_eq u))
  intro V m
  rw [Law.prob,show μ = rateLaw X p (capacity a j) from rfl,rateLaw,Law.pair_E]
  simp only [hotSet,Law.const]
  exact hot_sparse C p g.base e (by positivity)
    (pow_le_one₀ (by positivity) ((div_le_one tp).mpr (by linarith))) hot' (sparse_part s m)

end Wind
end Gap

end PD3
