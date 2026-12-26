module

public import PD3.CloudDepth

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

theorem two_bounds {Ω : Type} [Fintype Ω] (μ : Law Ω) {f g : Ω → ℝ} {a b : ℝ}
    (u : ∀ w, 0 ≤ f w) (v : ∀ w, 0 ≤ g w) (p : 0 < a) (q : 0 < b)
    (s : μ.E f ≤ a) (t : μ.E g ≤ b) :
    ∃ w, f w ≤ 2*a ∧ g w ≤ 2*b := by
  by_contra! h
  have m (w) : 0 < (b*f w + a*g w) - 2*a*b := by
    rcases le_or_gt (f w) (2*a) with y|y
    · linarith only [mul_lt_mul_of_pos_left (h w y) p,mul_nonneg q.le (u w)]
    linarith only [mul_lt_mul_of_pos_left y q,mul_nonneg p.le (v w)]
  have z := μ.pos m
  rw [Law.sub,Law.const,Law.add,Law.const_mul,Law.const_mul] at z
  linarith only [z,mul_le_mul_of_nonneg_left s q.le,mul_le_mul_of_nonneg_left t p.le]

variable [Nonempty X]

theorem choose_pins (l : List I) (A : Finset X) (x : X)
    (g : RangeOK B N J) (a : Levels) (room : Room a J k)
    (h : 2 ≤ t) (hj : j ≤ J) (dt : a.δ = 1/t^104)
    (e : ∀ i, S.edge i ∈ G.edges)
    (one : (S.circuit.deck p).OnePoint a (Sparse G B 2))
    (price : priceFactor B * ((B^r:ℕ):ℝ)^3 * ((1/t)^90)^6 ≤ 1/2)
    (hot' : ∀ y, (joint p).prob (fun w => y ∈ hot G (B^r) q S l w) ≤
      ((1/t)^1000)^(6*2^(r+1))) :
    ∃ U : Finset X, (U.card:ℝ) ≤ 2*capacity a j ∧
      (joint p).prob (fun w =>
        ¬Frequent G (width B (B^r) j) (width B (B^r) j)
          (blocked C B J (B^r) ((probe S p A x (U,w)).cloud G (B^r) q l))) ≤
        2*depthCost B (B^r) N j 1 := by
  have u := cloud_depth C S p l A x g a room h hj dt e one price hot'
  rw [Law.prob,rateLaw,Law.pair_E] at u
  have m := a.N_pos.trans_le (mult_bounds a j).2.2.1
  have n : capacity a j ≤ vol X := by linarith only [m,capacity_half C g room hj]
  have z : 0 < depthCost B (B^r) N j 1 := by unfold depthCost; positivity
  exact two_bounds _ (fun _ => Nat.cast_nonneg _) (fun _ => Law.nonneg_E _ fun _ =>
    (ind_mem _).1) m z (mark_mean m.le n).le u

end Wind
end Gap

end PD3
