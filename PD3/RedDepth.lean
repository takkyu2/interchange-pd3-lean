module

public import PD3.LocalRisk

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

theorem red_depth (S : Schedule I X) (p : I → Law Bool) (l : List I)
    (x : X) (F U : Finset X) (m : ℝ) (g : RangeOK B N J) {t : ℝ}
    (h : 2 ≤ t) (hj : j ≤ J) (k : width B (B^r) j ≤ R)
    (e : ∀ i, S.edge i ∈ G.edges)
    (price : priceFactor B * ((B^r:ℕ):ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (small : ∀ T, Sparse G B 2 T → T.card ≤ 6*2^j →
      (rateLaw X p m).prob (fun o => x ∉ F ∪ o.1 ∧ T ⊆ obstacles S F U x o) ≤
        (2*(1/t^104))^(T.card-1))
    (hot' : ∀ y, (joint p).prob (fun w => y ∈ hot G (B^r) q S l w) ≤
      ((1/t)^1000)^(6*2^(r+1))) :
    (rateLaw X p m).prob (fun o => x ∉ F ∪ o.1 ∧
      ¬Frequent G R (width B (B^r) j)
        (red Z B J (B^r) (obstacles S F U x o ∪ hot G (B^r) q S l o.2))) ≤
      depthCost B (B^r) N j (t^103) := by
  let good (o : SampleSpace I X) := x ∉ F ∪ o.1
  let H (o : SampleSpace I X) := hot G (B^r) q S l o.2
  have tp : 0 < t := by linarith
  have u (T) (hT : Sparse G B 2 T) :
      (rateLaw X p m).prob (fun o => T ⊆ H o) ≤ ((1/t)^1000)^T.card := by
    rw [Law.prob,rateLaw,Law.pair_E]
    simp only [H,Law.const]
    exact hot_sparse Z p g.base e (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one tp).mpr (by linarith))) hot' hT
  have a := joint_local (rateLaw X p m) good (obstacles S F U x) H h small u
  have bp : 0 < B := by linarith [g.base]
  refine le_trans ?_ (depth_risk Z _ _ g (pow_pos bp r) hj (by positivity) price a)
  refine Law.prob_mono _ ?_
  rintro o ⟨h₁,h₂⟩ y
  apply h₂
  intro T t z hz
  have span : Spans G (width B (B^r) j) T :=
    fun x hx i hi => t x hx i (hi.trans k)
  obtain ⟨b,c,e,f⟩ := y T span z hz
  refine ⟨b,c,e,fun h => f ?_⟩
  rw [ite_eq_left (show good o from h₁)]
  obtain ⟨i,l,m⟩ := h
  exact ⟨i,l,shadow_of_atom Z m⟩

end Gap

end PD3
