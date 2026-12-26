module

public import PD3.SurveyJumpFamily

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
  (u : I × X → ℝ) {z : I × X}
variable {t d : ℕ} {W : Finset X}
variable {Y : Finset (I × X)} {f : I → ℝ}
variable {ι : Type} [Fintype ι] {Z : ι → X → ℝ}

def surcharge (B j R r t : ℕ) (K low : ℝ) (m : ℕ) :=
  12*K^2*((m:ℝ)*size (4*r)*(2*squareLoss B j R r t K low))

def openLoss (B j R r t : ℕ) (K low : ℝ) (m : ℕ) :=
  denseLoss B j R r t K low + 4*surcharge B j R r t K low m

theorem surcharge_nn (B j R r t m : ℕ) (p : 0 ≤ K) (k : 0 < low) :
    0 ≤ surcharge B j R r t K low m := by
  have := (bundle_nonneg B j R r t p k).1
  unfold surcharge size
  positivity

variable (b : D.Sectioned G N f) (c : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)
  {τ : ℕ} {A E : ℝ}
variable {m₀ : ℕ} (limit : D.chosen.card ≤ m₀) (top : Moving.Top N t)
  (line : D.Usable G N r d)
include a v b c limit top line

theorem dense_work (ac : A ≤ capPrice B j R r t K low)
    (a₁ : G.energy ∅ (D.coupling f Z s) ≤ A * D.familyWork f Z)
    {M : ℝ} (n : 0 ≤ M)
    (d : (∑ x, D.current f x * D.coupling f Z s x)^2 ≤ M * D.familyWork f Z) :
    D.familyWork f Z ≤ (stressPrice B j R r t K low + surcharge B j R r t K low m₀) * vol X + 12 * M := by
  rcases (D.family_nonneg f Z).eq_or_lt with z|z
  · rw [← z]
    have := stress_nn B j R r t v.bound v.positive
    have := surcharge_nn B j R r t m₀ v.bound v.positive
    unfold vol
    positivity
  apply le_of_mul_le_mul_right _ z
  have g := work_split v f Z s
  have h (w x y z : ℝ) (a : w = 2 * (x-y-z)) : w*w ≤ 12*(x^2+y^2+z^2) := by
    rw [a]
    linarith only [sq_nonneg (x+y),sq_nonneg (x+z),sq_nonneg (y-z)]
  have k := a.totalOff_square v b c top line limit (a₁.trans (mul_le_mul_of_nonneg_right ac z.le))
  unfold stressPrice surcharge
  unfold openPrice at k
  linarith only [k,jump_square v c b.1,d,h _ _ _ _ g]

theorem dense_family (u : Tent.RangeEnd N τ)
    (ac : A ≤ capPrice B j R r t K low)
    (a₀ : 0 ≤ A) (e₀ : 0 ≤ E)
    (a₁ : G.energy ∅ (D.coupling f Z s) ≤ A * D.familyWork f Z)
    (e₁ : Moving.level C (D.coupling f Z s) t D.x ^ 2 ≤ E * D.familyWork f Z) :
    ∑ i, D.testCost f (Z i) ≤ openLoss B j R r t K low m₀ * vol X +
      48 * Tent.dualLoss τ t * A * Tent.modes G (D.current f) τ +
      144 * E * (∑ x, D.current f x)^2 := by
  let M := Tent.dualLoss τ t * Tent.modes G (D.current f) τ * A +
    3 * (∑ x, D.current f x)^2 * E
  have k := Tent.dual_nonneg τ t
  have w := Tent.modes_nonneg (D.current f) G τ
  have d₁ := Tent.dual C (D.current f) (D.coupling f Z s) D.x top u
  have d : (∑ x, D.current f x * D.coupling f Z s x)^2 ≤ M * D.familyWork f Z := by
    refine (d₁.trans (add_le_add (mul_le_mul_of_nonneg_left a₁ (mul_nonneg k w))
      (mul_le_mul_of_nonneg_left e₁ (by positivity)))).trans_eq ?_
    unfold M
    ring
  have y := a.dense_work v b c limit top line ac a₁ (by unfold M; positivity) d
  unfold openLoss denseLoss
  unfold M at y
  linarith only [v.family_energy f Z b.1 c,y]

end Layout

end Survey
end Gap

end PD3
