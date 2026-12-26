module

public import PD3.FreeCost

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

variable {ι : Type} [Fintype ι] {f : I → ℝ} {Z : ι → X → ℝ}
  (b : ∀ i, |f i| ≤ 1) (c : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)

def baseLoss (B j R r t : ℕ) (K low : ℝ) :=
  8*K + 4*forceLoss B j R r t K low

theorem base_nonneg (B j R r t : ℕ) (p : 0 ≤ K) (y : 0 < low) :
    0 ≤ baseLoss B j R r t K low := by
  have := force_nonneg B j R r t p y
  unfold baseLoss
  positivity

variable {τ : ℕ} {A E : ℝ}
include a v b c

theorem family_cost (m : Moving.Top N t) (u : Tent.RangeEnd N τ)
    (p : fixedPin D C B J R q l) (e : (D.P.card:ℝ)^2 ≤ vol X)
    (a₀ : 0 ≤ A) (e₀ : 0 ≤ E)
    (a₁ : G.energy ∅ (D.coupling f Z s) ≤ A * D.familyWork f Z)
    (e₁ : Moving.level C (D.coupling f Z s) t D.x ^ 2 ≤ E * D.familyWork f Z) :
    ∑ i, D.testCost f (Z i) ≤ baseLoss B j R r t K low * vol X +
      48 * Tent.dualLoss τ t * A * Tent.modes G (D.current f) τ +
      144 * E * (∑ x, D.current f x)^2 := by
  let M := Tent.dualLoss τ t * Tent.modes G (D.current f) τ * A +
    3 * (∑ x, D.current f x)^2 * E
  have k := Tent.dual_nonneg τ t
  have w := Tent.modes_nonneg (D.current f) G τ
  have d₁ := Tent.dual C (D.current f) (D.coupling f Z s) D.x m u
  have d : (∑ x, D.current f x * D.coupling f Z s x)^2 ≤ M * D.familyWork f Z := by
    refine (d₁.trans (add_le_add (mul_le_mul_of_nonneg_left a₁ (mul_nonneg k w))
      (mul_le_mul_of_nonneg_left e₁ (by positivity)))).trans_eq ?_
    unfold M
    ring
  have y := a.family_work v b c m p e (by unfold M; positivity) d
  unfold baseLoss
  unfold M at y
  linarith only [v.family_energy f Z b c,y]

end Layout
end Probe
end Gap

end PD3
