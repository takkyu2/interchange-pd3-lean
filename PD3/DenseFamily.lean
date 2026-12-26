module

public import PD3.JumpFamily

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

variable {Y : Finset (I × X)} {f : I → ℝ}

variable {ι : Type} [Fintype ι] {Z : ι → X → ℝ}

def capPrice (B j R r t : ℕ) (K low : ℝ) :=
  spatialLoss B j R r K low + 2*productLoss B j R r t K low

def stressPrice (B j R r t : ℕ) (K low : ℝ) :=
  12 * (K^2 * shiftPrice B j R r K low (capPrice B j R r t K low) + K*(4/low))

def denseLoss (B j R r t : ℕ) (K low : ℝ) :=
  8*K + 4*stressPrice B j R r t K low

theorem stress_nn (B j R r t : ℕ) (p : 0 ≤ K) (k : 0 < low) :
    0 ≤ stressPrice B j R r t K low := by
  obtain ⟨e,u,_⟩ := losses B j R r t p k
  have := (bundle_nonneg B j R r t p k).2
  have w := localLoss_nonneg B j (2*r) R
  unfold stressPrice shiftPrice capPrice
  positivity

variable (b : D.Sectioned G N f) (c : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)
  {τ : ℕ} {A E : ℝ}
include a v b c

theorem dense_work (ac : A ≤ capPrice B j R r t K low)
    (a₁ : G.energy ∅ (D.coupling f Z s) ≤ A * D.familyWork f Z)
    {M : ℝ} (n : 0 ≤ M)
    (d : (∑ x, D.current f x * D.coupling f Z s x)^2 ≤ M * D.familyWork f Z) :
    D.familyWork f Z ≤ stressPrice B j R r t K low * vol X + 12 * M := by
  rcases (D.family_nonneg f Z).eq_or_lt with z|z
  · rw [← z]
    have := stress_nn B j R r t v.bound v.positive
    unfold vol
    positivity
  apply le_of_mul_le_mul_right _ z
  have g := work_split v f Z s
  have h (w x y z : ℝ) (a : w = 2 * (x-y-z)) : w*w ≤ 12*(x^2+y^2+z^2) := by
    rw [a]
    linarith only [sq_nonneg (x+y),sq_nonneg (x+z),sq_nonneg (y-z)]
  have k := a.totalOff_square v b c (a₁.trans (mul_le_mul_of_nonneg_right ac z.le))
  unfold stressPrice
  linarith only [k,jump_square v c b.1,d,h _ _ _ _ g]

theorem dense_family (m : Moving.Top N t) (u : Tent.RangeEnd N τ)
    (ac : A ≤ capPrice B j R r t K low)
    (a₀ : 0 ≤ A) (e₀ : 0 ≤ E)
    (a₁ : G.energy ∅ (D.coupling f Z s) ≤ A * D.familyWork f Z)
    (e₁ : Moving.level C (D.coupling f Z s) t D.x ^ 2 ≤ E * D.familyWork f Z) :
    ∑ i, D.testCost f (Z i) ≤ denseLoss B j R r t K low * vol X +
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
  have y := a.dense_work v b c ac a₁ (by unfold M; positivity) d
  unfold denseLoss
  unfold M at y
  linarith only [v.family_energy f Z b.1 c,y]


omit a v b c in
theorem cap_global (B j R r t : ℕ) (k : 0 ≤ K) (z : 0 < low) :
    spatialLoss B j R r K low ≤ capPrice B j R r t K low :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (bundle_nonneg B j R r t k z).2)

omit a v b c in
theorem cap_local {d T : ℕ} (B j R r t : ℕ) (k : 0 ≤ K) (z : 0 < low)
    (e : 0 < d) (w : 0 < T) :
    productLoss B j R r t K low * (1/T+1/d) ≤ capPrice B j R r t K low := by
  have b₁ := (losses B j R r t k z).2.1
  have b₂ := (bundle_nonneg B j R r t k z).2
  have h : 1/(T:ℝ)+1/d ≤ 2 := by
    have x := one_div_le_one_div_of_le zero_lt_one (show (1:ℝ) ≤ T by exact_mod_cast w)
    have y := one_div_le_one_div_of_le zero_lt_one (show (1:ℝ) ≤ d by exact_mod_cast e)
    linarith only [x,y]
  unfold capPrice
  linarith only [b₁,mul_le_mul_of_nonneg_left h b₂]

end Layout
end Probe
end Gap

end PD3
