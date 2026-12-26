module

public import PD3.SpectrumSealed

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}
open Probe.Layout
variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  {d T t τ m₀ : ℕ} {f : I → ℝ} (limit : D.chosen.card ≤ m₀)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.Usable G N r d)

def whole (B j R r t τ m₀ : ℕ) (K low : ℝ) :=
    magnitude (openLoss B j R r t K low m₀)
      (48*Tent.dualLoss τ t*spatialLoss B j R r K low)
      (144*anchorLoss B j R r t K low)

def band (B j R r t τ m₀ : ℕ) (K low : ℝ) :=
    magnitude (openLoss B j R r t K low m₀)
      (96*Tent.dualLoss τ t*productLoss B j R r t K low)
      (18432*squareLoss B j R r t K low)

theorem nonnegative (B j R r t τ m₀ : ℕ) (K low : ℝ) :
    0 ≤ whole B j R r t τ m₀ K low ∧ 0 ≤ band B j R r t τ m₀ K low := by
  unfold whole band magnitude
  constructor <;> positivity

include a v limit b top endp line

theorem whole_bound :
    D.testCost f (fun _ => 1) ≤
    whole B j R r t τ m₀ K low *
    (vol X + Tent.modes G (D.current f) τ + (∑ x, D.current f x)^2/d) := by
  refine (a.global_cost v limit b top endp line).trans (le_trans (le_of_eq ?_)
    (triple_bound (by unfold vol; positivity) (Tent.modes_nonneg ..)
      (div_nonneg (sq_nonneg _) (Nat.cast_nonneg d)) _ _ _))
  ring

theorem band_bound (e : 16*T ≤ N) (g : d ≤ T) :
    (∑ x, D.testCost f (Tent.weight G T x)) ≤
    band B j R r t τ m₀ K low *
    (vol X + Tent.modes G (D.current f) τ/d + (∑ x, D.current f x)^2/N) := by
  have k := a.span_pos line
  have j₁ : 1/(T:ℝ) ≤ 1/(d:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast g)
  have h₁ := Tent.modes_nonneg (D.current f) G τ
  have h₂ := (bundle_nonneg B j R r t v.bound v.positive).2
  have h₃ := Tent.dual_nonneg τ t
  refine (a.local_cost v limit b top endp line (k.trans_le g) e).trans
    (le_trans ?_ (triple_bound (by unfold vol; positivity)
      (div_nonneg h₁ (Nat.cast_nonneg d))
      (div_nonneg (sq_nonneg _) (Nat.cast_nonneg N)) _ _ _))
  have j₂ := mul_le_mul_of_nonneg_left j₁
    (show 0 ≤ 48 * Tent.dualLoss τ t * productLoss B j R r t K low *
      Tent.modes G (D.current f) τ by positivity)
  simp only [div_eq_mul_inv] at j₂ ⊢
  linarith only [j₂]

end Layout
end Survey
end Gap

end PD3
