module

public import PD3.TentTrace

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}



def testCost (f : I → ℝ) (u : X → ℝ) :=
  Current.energy D.bare D.p D.cut (mask D.unmarked (D.test f u))

def flow (f : I → ℝ) (u : X → ℝ) :=
  traceFlow D.bare D.p D.cut (D.test f u)

theorem testCost_nonneg (f : I → ℝ) (u : X → ℝ) : 0 ≤ D.testCost f u :=
  sum_nonneg fun _ _ => (joint D.p).nonneg_E fun _ => sq_nonneg _

theorem masked_trace (w : D.Active) (N : ℕ) (g : I × X → I × X → ℝ) :
    traceWith D.bare D.p (mask D.unmarked g) (kernel D.bare D.p D.cut D.base (rate N)) =
    traceWith D.bare D.p g (kernel D.bare D.p D.cut D.base (rate N)) := by
  refine (joint D.p).congr fun v => sum_congr rfl fun z _ => ?_
  by_cases k : z ∈ D.unmarked
  · rw [opposite (D.bare_grounded w) (rate_nonneg N) _ _ (mem_union_right D.P k)]
    simp
  simp [row,mask,k]

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}


variable {t : ℕ}


variable {f : I → ℝ} {k T : ℕ} {x : X} {w : I → Bool}

include a v

theorem test_flow (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (b : D.Sectioned G N f) (x : X) (d : 16*T ≤ N) (e : T ≤ 2^t) (u : 0 < T) :
    D.flow f (Tent.weight G T x)^2 ≤
    2*delayCost B j R r t K low*D.testCost f (Tent.weight G T x) +
      2*tentCost B j R r t K low ^ 2 := by
  let g := D.test f (Tent.weight G T x)
  have j₁ := a.trace_bound v m p (mask D.unmarked g)
  rw [D.masked_trace v.active,← v.trace_mask] at j₁
  have l₀ := pow_le_pow_left₀ (abs_nonneg _) (a.tent_bound v m p b x d e u) 2
  rw [sq_abs] at l₀
  have z := sq_nonneg (traceFlow D.bare D.p D.cut g -
    2*traceWith D.bare D.p g (kernel D.bare D.p D.cut D.base (rate N)))
  unfold flow testCost
  unfold g at *
  linarith only [j₁,l₀,z]

theorem flow_aggregate (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (b : D.Sectioned G N f) (d : 16*T ≤ N) (e : T ≤ 2^t) (u : 0 < T) :
    (∑ x, D.flow f (Tent.weight G T x)^2) ≤
    2*delayCost B j R r t K low*(∑ x, D.testCost f (Tent.weight G T x)) +
      2*tentCost B j R r t K low ^ 2 * vol X := by
  refine (sum_le_sum (s := univ) fun x _ => a.test_flow v m p b x d e u).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,vol,mul_comm (Fintype.card X:ℝ)]

end Layout
end Probe
end Gap

end PD3
