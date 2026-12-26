module

public import PD3.CurrentBudget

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


variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d : ℕ} {good : (I → Bool) → Prop}

namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

theorem pin_square (C : Chart 3 N G) (k : 0 < N) (u : (D.P.card:ℝ)^2 ≤ vol X) :
    D.P.card ≤ N^2 := by
  rw [C.vol_eq] at u
  have h : (1:ℝ) ≤ N := by exact_mod_cast k
  have e := u.trans (pow_le_pow_right₀ h (show 3 ≤ 4 by decide))
  have r : (D.P.card:ℝ) ≤ (N:ℝ)^2 := by
    exact le_of_sq_le_sq (by rw [← pow_mul]; exact e) (by positivity)
  exact_mod_cast r

include a v b top endp line

theorem whole_rate :
    rateCost D.C₀.wiring D.p D.P (GateCharge.spatial D.C₀ f) D.w ≤
    wholePrice N B j R r t τ K low *
      (vol X + Tent.modes G (D.current f) τ + (∑ x, D.current f x)^2/d) := by
  have k := a.whole_bound v b top endp line
  have eq : D.test f (fun _ => 1) = GateCharge.spatial D.C₀ f :=
    congrArg (GateCharge.spatial D.C₀) (show D.weightedField f (fun _ => 1) = f by funext i; simp [weightedField])
  obtain ⟨_,U,W,u,w,p,l₁,l₂⟩ := b
  have y := a.dense_trace v top (a.fixed line) u w p l₁ l₂
  let E := D.testCost f (fun _ => 1)
  let A := windingCost N B j R r t K low
  have d : traceFlow D.bare D.p D.cut (GateCharge.spatial D.C₀ f) ^ 2 ≤ E * A := by
    unfold E testCost
    rw [eq]
    exact y
  have m : 0 ≤ E := D.testCost_nonneg ..
  have z : refEnergy D.C₀.wiring D.p D.P (GateCharge.spatial D.C₀ f) D.w = E := by
    unfold E testCost
    rw [eq]
    rfl
  rw [rateCost,z,wholePrice,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by positivity))
  change 3 * E + 2 * traceFlow D.bare D.p D.cut (GateCharge.spatial D.C₀ f) ^ 2 ≤
    (3 + 2 * |A|) * E
  linarith only [d,mul_le_mul_of_nonneg_left (le_abs_self A) m]

theorem band_rate (e : 16*T ≤ N) (k : T ≤ 2^t) (g : d ≤ T) :
    (∑ x, rateCost D.C₀.wiring D.p D.P (D.test f (Tent.weight G T x)) D.w) ≤
    bandPrice B j R r t τ K low *
      (vol X + Tent.modes G (D.current f) τ/d + (∑ x, D.current f x)^2/N) := by
  let E := ∑ x, D.testCost f (Tent.weight G T x)
  let A := delayCost B j R r t K low
  let U := vol X + Tent.modes G (D.current f) τ/d + (∑ x, D.current f x)^2/N
  have y := a.flow_aggregate v top (a.fixed line) b e k ((a.span_pos line).trans_le g)
  have m : 0 ≤ E := sum_nonneg fun _ _ => D.testCost_nonneg ..
  have n : vol X ≤ U :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (div_nonneg (Tent.modes_nonneg ..)
      (Nat.cast_nonneg d))) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg N))
  simp only [rateCost,sum_add_distrib,← mul_sum]
  rw [bandPrice,add_mul,mul_assoc]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (a.band_bound v b top endp line e g)
    (by positivity)) (mul_le_mul_of_nonneg_left n (by positivity)))
  change 3 * E + 2 * (∑ x, D.flow f (Tent.weight G T x) ^ 2) ≤
    (3 + 4 * |A|) * E + 4 * tentCost B j R r t K low^2 * vol X
  unfold E A at *
  linarith only [y,mul_le_mul_of_nonneg_right (le_abs_self (delayCost B j R r t K low)) m]

end Layout
end Probe
end Gap

end PD3
