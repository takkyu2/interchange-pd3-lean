module

public import PD3.LocalCirculation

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

def assembled (D : Probe I X) (f : I → ℝ) (Z : ι → X → ℝ) (z : I × X) :=
  ∑ i, Z i (D.C.edge z.1).x * D.response f (Z i) z

def responseLoss (D : Probe I X) (G : Ground X) (B j R r : ℕ) (l : List I)
    (f : I → ℝ) (Z : ι → X → ℝ) (x : X) :=
  ∑ i, D.expense G B j R r l (D.response f (Z i)) x

theorem responseLoss_nonneg (D : Probe I X) (G : Ground X) (B j R r : ℕ) (l : List I)
    (f : I → ℝ) (Z : ι → X → ℝ) (x : X) :
    0 ≤ responseLoss D G B j R r l f Z x := sum_nonneg fun _ _ => D.expense_nonneg ..

theorem mix_scalar (x y : ι → ℝ) (b : ∑ i, x i ^ 2 ≤ 1) :
    (∑ i, x i * y i)^2 ≤ ∑ i, y i ^ 2 :=
  (sum_mul_sq_le_sq_mul_sq univ x y).trans
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) b)

include a v

omit a in
theorem responseLoss_total (C : Chart 3 N G) (B j R r : ℕ) (f : I → ℝ) (Z : ι → X → ℝ) :
    ∑ x, responseLoss D G B j R r l f Z x ≤ siteCost B j R r K low * D.familyWork f Z := by
  unfold responseLoss familyWork
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => expense_bound _ v C B j R r (v.driven_idle _)

variable (g : ∀ x, ∑ i, Z i x ^ 2 ≤ 1)
include g

theorem mixed_outside (f : I → ℝ) (touch : (D.C.edge z.1).Touch z.2) (e : z ∉ D.unmarked)
    (m : ∃ n, 2*r < G.dist z.2 (D.truePerm^[n] z).2) :
    (assembled D f Z z - D.coupling f Z s (D.C.edge z.1).x)^2 ≤
      2 * responseLoss D G B j R r l f Z z.2 +
      2 * ∑ i, Grid.charge G ∅ (D.potentialAt (D.response f (Z i)) ∘ s) z.2 1 := by
  unfold assembled coupling responseLoss
  rw [← sum_sub_distrib, mul_sum,mul_sum,← sum_add_distrib]
  simp only [← mul_sub]
  refine (mix_scalar _ _ (g (D.C.edge z.1).x)).trans (sum_le_sum fun i _ => ?_)
  let u := D.response f (Z i)
  have k := step_square (D.potentialAt u ∘ s) (v.edges z.1) touch
  simp only [comp_apply] at k
  unfold u at k
  have b := a.leaving v (D.response f (Z i)) e m
  linarith only [b,k,sq_nonneg (D.response f (Z i) z - 2*D.potentialAt (D.response f (Z i))
      (s z.2) + D.potentialAt (D.response f (Z i)) (s (D.C.edge z.1).x))]

omit a in
theorem mixed_inside (C : Chart 3 N G) (B j R : ℕ) (f : I → ℝ) (c : Closed D.truePerm Y) {y : I × X}
    (close : ∀ w ∈ Y, G.dist y.2 w.2 ≤ 2*r) (w : z ∈ Y) (e : z ∉ D.unmarked) :
    (assembled D f Z z)^2 ≤ responseLoss D G B j R r l f Z z.2 := by
  exact (mix_scalar _ _ (g (D.C.edge z.1).x)).trans
    (sum_le_sum fun i _ => inside_zero (D.response f (Z i)) C c close (v.driven_zero _) w e)

end Layout
end Probe
end Gap

end PD3
