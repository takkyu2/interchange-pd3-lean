module

public import PD3.SurveyAnchor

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


def Usable (G : Ground X) (N r d : ℕ) :=
  r ≤ d ∧ d ≤ N ∧ ∃ W, Spans G d W ∧ W.Nonempty ∧ W ⊆ insert D.x D.A ∧
    ∀ x ∈ W, (D.i₀,x) ∉ D.chosen

open Probe.Layout
variable {C : Chart 3 N G} {q : ℝ} {s : X → X}
namespace Layout
variable {D} (a : D.Layout C B J j R r q l s) (v : D.Window G l h K low)
  (u : I × X → ℝ) {z : I × X}
variable {t d : ℕ} {W : Finset X}
include a

theorem span_pos (u : D.Usable G N r d) : 0 < d :=
  lt_of_lt_of_le (by decide : 0 < 16) (a.inner.trans (a.outer.trans u.1))

include v

theorem pinned_mean (m : Moving.Top N t) (k : D.Idle h u) (p : ∀ z ∈ D.stops, u z = 0)
    (b : D.Usable G N r d) (x : X) :
    Moving.level C (D.potentialAt u ∘ s) t x ^ 2 ≤
      anchorLoss B j R r t K low / d * D.bareWork u := by
  have y := a.span_pos b
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity : (0:ℝ) < d)]
  obtain ⟨e,n,_,g,c,z,unread⟩ := b
  exact a.anchors v u m k p g c z unread e n x

theorem pinned_local (m : Moving.Top N t) (k : D.Idle h u) (p : ∀ z ∈ D.stops, u z = 0)
    (b : D.Usable G N r d) {T : ℕ} (e : T ≤ N) {S : Finset X} (c : S.card ≤ 27*T^3) :
    ∑ x ∈ S, (D.potentialAt u (s x))^2 ≤
      (2*Tent.centerLoss t*T^2*spatialLoss B j R r K low +
        54*T^3*(anchorLoss B j R r t K low/d))*D.bareWork u := by
  let f := D.potentialAt u ∘ s
  let y := Moving.level C f t D.x
  have t₁ := a.pinned_mean v u m k p b D.x
  have t₂ := (Tent.centered C f D.x m c e).trans (mul_le_mul_of_nonneg_left (a.grid u v k)
    (mul_nonneg (Tent.center_pos _) (sq_nonneg _)))
  have l₀ : (S.card:ℝ)*y^2 ≤ 27*T^3*(anchorLoss B j R r t K low / d * D.bareWork u) :=
    mul_le_mul (by exact_mod_cast c) t₁ (sq_nonneg _) (by positivity)
  have q (x) : f x ^ 2 ≤ 2*(f x-y)^2 + 2*y^2 := by
    linarith only [sq_nonneg (f x - 2*y)]
  refine (sum_le_sum (s := S) (fun x _ => q x)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold y at *
  linarith only [t₂,l₀]

end Layout

end Survey
end Gap

end PD3
