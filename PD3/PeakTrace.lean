module

public import PD3.LayerCost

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


variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}


variable {t : ℕ}


variable {f : I → ℝ} {k T : ℕ} {x : X} {w : I → Bool}

theorem peak_trace (D : Probe I X) (f : I → ℝ) (x : X) (T : ℕ)
    (H : I × X → I × X → ℝ) :
    traceWith D.bare D.p (D.test f (Tent.peak G T x)) H =
      ∑ k ∈ range T, traceWith D.bare D.p (D.test f (Tent.layer G k x)) H := by
  simp only [traceWith,row,D.test_row,Tent.peak_sum,mul_sum,sum_mul,Law.sum]
  exact sum_comm

include a v in
theorem peak_bound (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (b : D.Sectioned G N f) (x : X) (d : 16*T ≤ N) (e : T ≤ 2^t) :
    |traceWith D.bare D.p (D.test f (Tent.peak G T x))
      (kernel D.bare D.p D.cut D.base (rate N))| ≤
    (D.slit h (ball G x T)).card * (2*greenCost B j R r t K low * (t+1)) := by
  rw [peak_trace]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun k hk =>
    a.layer_cost v m p b x (by have := mem_range.mp hk; omega : 16*k < N) (mem_range.mp hk)).trans ?_)
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul ..)
  intro z _
  rw [← mul_sum]
  have u := a.green_nonneg v m p
  exact mul_le_mul_of_nonneg_left ((Tent.margin_sum ..).trans (Tent.toll_le e)) (by positivity)

end Layout
end Probe
end Gap

end PD3
