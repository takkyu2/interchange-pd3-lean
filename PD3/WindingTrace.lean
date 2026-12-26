module

public import PD3.BoundaryCount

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


def shortCost (N B j R r t : ℕ) (K low : ℝ) :=
  8192 * greenCost B j R r t K low ^ 2 * (2+4*K) * (Real.log (2*N^2*K+1) + 1)

def windingCost (N B j R r t : ℕ) (K low : ℝ) :=
  2*delayCost B j R r t K low + 2*shortCost N B j R r t K low

variable {T U : Finset X}
include a v

omit a in
theorem short_rate (C : Chart 3 N G) (m : Moving.Top N t) (z : D.P.card ≤ N^2)
    (c : T.card ≤ 2*N^2) (e : U.card ≤ 2*N^2) (B j R r : ℕ) :
    16*(16*greenCost B j R r t K low / N)^2*
      carrying D.cut D.base D.unmarked (D.slit h T) (D.slit h U) (rate N)*
      (entropyBound (D.slit h T)+entropyBound (D.slit h U)) ≤
    shortCost N B j R r t K low := by
  have n : 0 < N := (Nat.zero_le _).trans_lt m.1
  have b := v.carrying_bound C n z c e
  have k := v.bound
  have y (W : Finset X) : 0 ≤ entropyBound (D.slit h W) := zero_le_one.trans (entropy_ge _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left b (by positivity))
    (add_le_add (v.face_entropy c) (v.face_entropy e)) (add_nonneg (y T) (y U))
    (by positivity)).trans_eq ?_
  unfold shortCost
  field_simp
  ring

/-- The bound depends on the mesh only through the number of candidates
incident to a site and the lower bound on their probabilities. -/
theorem winding_trace (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (z : D.P.card ≤ N^2) (c : T.card ≤ 2*N^2) (e : U.card ≤ 2*N^2)
    (b : spaced G N T U) {f : I → ℝ} (d : D.primitive T f) (i : D.primitive U f) :
    traceFlow D.bare D.p D.cut (GateCharge.spatial D.C₀ f) ^ 2 ≤
      energy D.bare D.p D.cut (mask D.unmarked (GateCharge.spatial D.C₀ f)) *
        windingCost N B j R r t K low := by
  let g := mask D.unmarked (GateCharge.spatial D.C₀ f)
  have w := a.short_bare v m p b d i
  dsimp only at w
  have p₁ := w.trans (mul_le_mul_of_nonneg_left (short_rate v C m z c e B j R r)
    (sum_nonneg fun _ _ => (joint D.p).nonneg_E fun _ => sq_nonneg _))
  have p₂ := a.trace_bound v m p g
  rw [v.trace_mask]
  change traceFlow D.bare D.p D.cut g ^ 2 ≤ energy D.bare D.p D.cut g * _
  have e := sq_nonneg (traceFlow D.bare D.p D.cut g -
    2 * traceWith D.bare D.p g (kernel D.bare D.p D.cut D.base (rate N)))
  unfold windingCost
  unfold g at *
  linarith only [e,p₁,p₂]

end Layout
end Probe
end Gap

end PD3
