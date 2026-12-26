module

public import PD3.TentMass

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

def tentCost (B j R r t : ℕ) (K low : ℝ) :=
  54*K*greenCost B j R r t K low*(t+1)

theorem weight_trace (D : Probe I X) (f : I → ℝ) (x : X) (T : ℕ)
    (H : I × X → I × X → ℝ) :
    traceWith D.bare D.p (D.test f (Tent.weight G T x)) H =
      Tent.coef T * traceWith D.bare D.p (D.test f (Tent.peak G T x)) H := by
  rw [traceWith,traceWith,← Law.const_mul]
  refine (joint D.p).congr fun w => ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [row,row,D.test_row,D.test_row,Tent.weight]
  ring

include a v in
theorem tent_bound (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (b : D.Sectioned G N f) (x : X) (d : 16*T ≤ N) (e : T ≤ 2^t) (u : 0 < T) :
    |traceWith D.bare D.p (D.test f (Tent.weight G T x))
      (kernel D.bare D.p D.cut D.base (rate N))| ≤ tentCost B j R r t K low := by
  rw [weight_trace,abs_mul,abs_of_nonneg (Tent.coef_le u).1]
  have l₀ := a.green_nonneg v m p
  have y := v.bound
  have k : ((D.slit h (ball G x T)).card : ℝ) ≤ 27*T^3*K := by
    apply (v.slit_card _).trans
    apply mul_le_mul_of_nonneg_right _ y
    have s : (ball G x T).card ≤ 27*T^3 := by
      refine (C.ball_card x T).trans ?_
      rw [show 27 = 3^3 by decide,← mul_pow]
      exact Nat.pow_le_pow_left (by omega) 3
    exact_mod_cast s
  refine (mul_le_mul (Tent.coef_le u).2 ((a.peak_bound v m p b x d e).trans
    (mul_le_mul_of_nonneg_right k (by positivity))) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold tentCost
  field_simp
  ring

end Layout
end Probe
end Gap

end PD3
