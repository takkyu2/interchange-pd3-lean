module

public import PD3.SourceFamily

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

def innerLoss (B j R r t : ℕ) (K low : ℝ) :=
  (size (2*r)*K)^2 * (4 * pointLoss B j R r t K low)

def forceLoss (B j R r t : ℕ) (K low : ℝ) :=
  12 * (K * portLoss B j R r K low + innerLoss B j R r t K low)

theorem force_nonneg (B j R r t : ℕ) (p : 0 ≤ K) (w : 0 < low) :
    0 ≤ forceLoss B j R r t K low := by
  have := port_nonneg B j R r p w
  have := (losses B j R r t p w).2.2
  unfold forceLoss innerLoss
  positivity

include a v b c

theorem outer_error :
    D.errorTerm f Z s (D.outerPorts G r h) ^ 2 ≤
      K * portLoss B j R r K low * vol X * D.familyWork f Z := by
  have t := D.family_error f Z b c s
    (fun i => a.outer_sum v (D.response f (Z i)) (v.driven_idle _) (v.driven_zero _))
  have d := D.family_nonneg f Z
  have q := port_nonneg B j R r v.bound v.positive
  exact t.trans ((mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card D.outer_subset)).trans v.slit_volume)
    (mul_nonneg q d)).trans_eq (by ring))

theorem inner_error (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (e : (D.P.card:ℝ)^2 ≤ vol X) :
    D.errorTerm f Z s (D.innerPorts G r h) ^ 2 ≤
      innerLoss B j R r t K low * vol X * D.familyWork f Z := by
  have k := D.family_error f Z b c s
    (fun i => a.inner_sum v (D.response f (Z i)) m p (v.driven_idle _) (v.driven_zero _))
  have w := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (v.inner_bound C r) 2
  rw [mul_pow] at w
  have y := w.trans (mul_le_mul_of_nonneg_right e (sq_nonneg _))
  have o := (losses B j R r t v.bound v.positive).2.2
  have y₁ := D.family_nonneg f Z
  have j₁ := mul_le_mul_of_nonneg_right y
    (show 0 ≤ pointLoss B j R r t K low * D.familyWork f Z by positivity)
  unfold innerLoss
  linarith only [k,j₁]

theorem family_work (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (e : (D.P.card:ℝ)^2 ≤ vol X) {M : ℝ} (n : 0 ≤ M)
    (d : (∑ x, D.current f x * D.coupling f Z s x)^2 ≤ M * D.familyWork f Z) :
    D.familyWork f Z ≤ forceLoss B j R r t K low * vol X + 12 * M := by
  rcases (D.family_nonneg f Z).eq_or_lt with z|z
  · rw [← z]
    have := force_nonneg B j R r t v.bound v.positive
    unfold vol
    positivity
  apply le_of_mul_le_mul_right _ z
  have g := v.family_split f Z s r
  have h (w x y z : ℝ) (a : w = 2 * (x+y-z)) : w*w ≤ 12*(x^2+y^2+z^2) := by
    rw [a]
    linarith only [sq_nonneg (x-y),sq_nonneg (x+z),sq_nonneg (y+z)]
  unfold forceLoss
  linarith only [a.outer_error v b c,a.inner_error v b c m p e,d,h _ _ _ _ g]

end Layout
end Probe
end Gap

end PD3
