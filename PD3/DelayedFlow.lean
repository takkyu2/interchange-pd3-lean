module

public import PD3.InverseDistance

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


variable {b : ℝ} {x y : I × X} {d : ℕ}

include a v in
theorem square_column (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (y : I × X) :
    ∑ z ∈ D.base, (kernel D.bare D.p D.cut D.base (rate N) z y)^2 ≤
      1000*N*(greenCost B j R r t K low)^2 := by
  rw [D.base_sum]
  exact Moving.square_sum C (f := fun x => D.damp (rate N) y (D.i₀,x)) (z := y.2)
    (fun x => Damped.nonneg (D.bare_grounded v.active) (rate_nonneg N) _ _ _)
    (fun x => a.decay v m p (D.i₀,x) y) m

def delayCost (B j R r t : ℕ) (K low : ℝ) :=
  4000*pointLoss B j R r t K low*(greenCost B j R r t K low)^2

/- The time-dependent product law may have arbitrarily many empty slots.
Only one discount is inserted per period. -/
include a v in
theorem trace_bound (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (g : I × X → I × X → ℝ) :
    (traceFlow D.bare D.p D.cut g -
      traceWith D.bare D.p g (kernel D.bare D.p D.cut D.base (rate N)))^2 ≤
      energy D.bare D.p D.cut g * delayCost B j R r t K low := by
  have h := Damped.long_trace (D.bare_grounded v.active) (rate_nonneg N)
    (a.square_column v m p) g
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun _ _ => (joint D.p).nonneg_E fun _ => sq_nonneg _))
  have e := a.diagonal_sum v p m
  rw [C.vol_eq] at e
  have w : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt m.1
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq ?_
  unfold delayCost rate
  field_simp
  ring

end Layout
end Probe
end Gap

end PD3
