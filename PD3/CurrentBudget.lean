module

public import PD3.DirectBand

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

def magnitude (A E F : ℝ) := |A| + |E| + |F|

theorem triple_bound {X Y Z : ℝ} (x : 0 ≤ X) (y : 0 ≤ Y) (z : 0 ≤ Z) (A E F : ℝ) :
    A*X + E*Y + F*Z ≤ magnitude A E F * (X + Y + Z) := by
  have a : A ≤ magnitude A E F := by
    unfold magnitude
    linarith only [le_abs_self A,abs_nonneg E,abs_nonneg F]
  have b : E ≤ magnitude A E F := by
    unfold magnitude
    linarith only [le_abs_self E,abs_nonneg A,abs_nonneg F]
  have c : F ≤ magnitude A E F := by
    unfold magnitude
    linarith only [le_abs_self F,abs_nonneg E,abs_nonneg A]
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right a x) (mul_le_mul_of_nonneg_right b y))
    (mul_le_mul_of_nonneg_right c z)

def wholePrice (N B j R r t τ : ℕ) (K low : ℝ) :=
  (3+2*|windingCost N B j R r t K low|) *
    magnitude (denseLoss B j R r t K low)
      (48*Tent.dualLoss τ t*spatialLoss B j R r K low)
      (144*anchorLoss B j R r t K low)

def bandPrice (B j R r t τ : ℕ) (K low : ℝ) :=
  (3+4*|delayCost B j R r t K low|) *
    magnitude (denseLoss B j R r t K low)
      (96*Tent.dualLoss τ t*productLoss B j R r t K low)
      (18432*squareLoss B j R r t K low) +
    4*tentCost B j R r t K low^2

theorem prices_nonneg (N B j R r t τ : ℕ) (K low : ℝ) :
    0 ≤ wholePrice N B j R r t τ K low ∧ 0 ≤ bandPrice B j R r t τ K low := by
  unfold wholePrice bandPrice magnitude
  constructor <;> positivity

include a v b top endp line

theorem whole_bound :
    D.testCost f (fun _ => 1) ≤
    magnitude (denseLoss B j R r t K low)
      (48*Tent.dualLoss τ t*spatialLoss B j R r K low)
      (144*anchorLoss B j R r t K low) *
    (vol X + Tent.modes G (D.current f) τ + (∑ x, D.current f x)^2/d) := by
  refine (a.global_cost v b top endp line).trans (le_trans (le_of_eq ?_)
    (triple_bound (by unfold vol; positivity) (Tent.modes_nonneg ..)
      (div_nonneg (sq_nonneg _) (Nat.cast_nonneg d)) _ _ _))
  ring

theorem band_bound (e : 16*T ≤ N) (g : d ≤ T) :
    (∑ x, D.testCost f (Tent.weight G T x)) ≤
    magnitude (denseLoss B j R r t K low)
      (96*Tent.dualLoss τ t*productLoss B j R r t K low)
      (18432*squareLoss B j R r t K low) *
    (vol X + Tent.modes G (D.current f) τ/d + (∑ x, D.current f x)^2/N) := by
  have k := a.span_pos line
  have j₁ : 1/(T:ℝ) ≤ 1/(d:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast g)
  have h₁ := Tent.modes_nonneg (D.current f) G τ
  have h₂ := (bundle_nonneg B j R r t v.bound v.positive).2
  have h₃ := Tent.dual_nonneg τ t
  refine (a.local_cost v b top endp line (k.trans_le g) e).trans
    (le_trans ?_ (triple_bound (by unfold vol; positivity)
      (div_nonneg h₁ (Nat.cast_nonneg d))
      (div_nonneg (sq_nonneg _) (Nat.cast_nonneg N)) _ _ _))
  have j₂ := mul_le_mul_of_nonneg_left j₁
    (show 0 ≤ 48 * Tent.dualLoss τ t * productLoss B j R r t K low *
      Tent.modes G (D.current f) τ by positivity)
  simp only [div_eq_mul_inv] at j₂ ⊢
  linarith only [j₂]

end Layout
end Probe
end Gap

end PD3
