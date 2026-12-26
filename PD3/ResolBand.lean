module

public import PD3.ResolLocal
public import PD3.TraceBudget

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


open Current.Resol

variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {t k : ℕ} {β M : ℝ} {x y : I × X}

variable {d τ T : ℕ} {f : I → ℝ}
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

theorem scalar_trace (F B H S Q : ℝ) (e : |B| ≤ Q) :
    F^2 ≤ 8*(F-B)^2 + 6*(F-H)^2 + 4*Q*|H-S| + 6*S^2 := by
  have t : B * (H-S) ≤ Q * |H-S| :=
    (le_abs_self _).trans ((abs_mul ..).le.trans
      (mul_le_mul_of_nonneg_right e (abs_nonneg _)))
  linarith only [t,sq_nonneg (B - 3*(B-F)),sq_nonneg (B-3*(F-H)),sq_nonneg (B-3*S),
    sq_nonneg (F-2*B)]

def earlyTrace (D : Probe I X) (h : I → Bool) (k : ℕ) (f : I → ℝ) (φ : X → ℝ) :=
  traceWith D.bare D.p (D.test f φ) (D.res h (rate (2^k)))

def earlyPower (D : Probe I X) (h : I → Bool) (G : Ground X) (k T : ℕ) (f : I → ℝ) :=
  ∑ x, earlyTrace D h k f (Tent.weight G T x) ^ 2

def longPrice (B j R r t : ℕ) (K low : ℝ) :=
  3 + 16*|delayCost B j R r t K low| + 12*|late B j R r t K low|

def resolPrice (N B j R r t τ : ℕ) (K low : ℝ) :=
  longPrice B j R r t K low * thinPrice B j R r t τ K low +
    8*|tentCost B j R r t K low| * |midPrice N B j R r t τ K low 90|

include v in
theorem res_mask (g : I × X → I × X → ℝ) :
    traceWith D.bare D.p (mask D.unmarked g) (D.res h (rate N)) =
      traceWith D.bare D.p g (D.res h (rate N)) := by
  refine (joint D.p).congr fun w => sum_congr rfl fun z _ => ?_
  by_cases k : z ∈ D.unmarked
  · rw [res,opposite (D.bare_grounded v.active) (rate_nonneg N) _ _ (mem_union_right D.P k)]
    simp
  simp [row,mask,k]

include a v b top line
theorem rate_one (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : 0 < T) (x : X) (k : ℕ) :
    let φ := Tent.weight G T x
    rateCost D.C₀.wiring D.p D.P (D.test f φ) D.w ≤
      longPrice B j R r t K low * D.testCost f φ +
      8*|tentCost B j R r t K low| * |midTrace D h N k f φ| +
      12 * earlyTrace D h k f φ ^ 2 := by
  intro φ
  let g := D.test f φ
  have p := a.fixed line
  have j₁ := a.trace_bound v top p (mask D.unmarked g)
  have j₂ := a.res_trace v top p (mask D.unmarked g)
  rw [D.masked_trace v.active,← v.trace_mask] at j₁
  rw [res_mask v,← v.trace_mask] at j₂
  have z := scalar_trace (D.flow f φ) _ (traceWith D.bare D.p g (D.res h (rate N)))
    (earlyTrace D h k f φ) _ ((a.tent_bound v top p b x e j₀ i).trans (le_abs_self _))
  change 3 * D.testCost f φ + 2 * D.flow f φ ^ 2 ≤ _
  have n := D.testCost_nonneg f φ
  have u := mul_le_mul_of_nonneg_left (le_abs_self (delayCost B j R r t K low)) n
  have w := mul_le_mul_of_nonneg_left (le_abs_self (late B j R r t K low)) n
  unfold longPrice testCost flow midTrace earlyTrace g φ at *
  linarith only [j₁,j₂,z,u,w]

include endp in
theorem resol_band (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : d ≤ T) (p : d^2 ≤ N)
    (c : 2^k ≤ d) (y : D.Axial G N f) :
    (∑ x, rateCost D.C₀.wiring D.p D.P (D.test f (Tent.weight G T x)) D.w) ≤
      resolPrice N B j R r t τ K low / 2^k * bulkSize D G f d τ +
      12 * earlyPower D h G k T f := by
  have g := a.span_pos line
  have l₁ := a.thin_gain v b top endp line e i p
  have l₂ := a.middle_sum v b top endp line e (g.trans_le i) (k := k) (by omega) y
  have s := sum_le_sum (s := univ) fun x _ => a.rate_one v b top line e j₀ (g.trans_le i) x k
  simp only [sum_add_distrib,← mul_sum] at s
  apply s.trans
  refine add_le_add ?_ le_rfl
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity : (0:ℝ) < 2^k)]
  have z := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (show (2:ℝ)^k ≤ d by exact_mod_cast c)
      (sum_nonneg (s := univ) fun x _ => D.testCost_nonneg f (Tent.weight G T x))).trans l₁)
    (show 0 ≤ longPrice B j R r t K low by unfold longPrice; positivity)
  have f₁ := (show 0 ≤ vol X by unfold vol; positivity).trans (bulk_volume D G f d τ)
  have z₂ := mul_le_mul_of_nonneg_left
    (l₂.trans (mul_le_mul_of_nonneg_right (le_abs_self _) f₁))
    (show 0 ≤ 8*|tentCost B j R r t K low| by positivity)
  unfold resolPrice
  linarith only [z,z₂]

end Layout
end Probe
end Gap

end PD3
