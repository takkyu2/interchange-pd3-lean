module

public import PD3.PinRegion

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


def fixedPin (D : Probe I X) (C : Chart 3 N G) (B J R : ℕ) (q : ℝ) (l : List I) :=
  ∃ x, (D.i₀,x) ∈ D.P ∧ ¬blocked C B J R (D.cloud G R q l) x

include a in
theorem fixed_of_span {U : Finset X} (w : Spans G r U) (n : U.Nonempty)
    (e : U ⊆ insert D.x D.A) : fixedPin D C B J R q l := by
  obtain ⟨x,m⟩ := n
  obtain ⟨y,hy,_,b⟩ := a.avoid U w _ m
  exact ⟨y,(in_face ..).mpr ⟨rfl,e hy⟩,b⟩

include a in
theorem fixed_of_line (e : Gap.diagonal C r ⊆ insert D.x D.A) :
    fixedPin D C B J R q l := by
  have := a.scales.atScale a.lev
  have := a.fits
  have := a.inner
  exact a.fixed_of_span (diagonal_spans C (by omega)) (diagonal_nonempty C _) e

def pointLoss (B j R r t : ℕ) (K low : ℝ) :=
  6 * siteCost B j R r K low +
  3 * Moving.resistanceLoss t * spatialLoss B j R r K low

theorem losses (B j R r t : ℕ) (h : 0 ≤ K) (p : 0 < low) :
    0 ≤ siteCost B j R r K low ∧ 0 ≤ spatialLoss B j R r K low ∧
    0 ≤ pointLoss B j R r t K low := by
  unfold pointLoss siteCost spatialLoss Moving.resistanceLoss wireLoss localLoss size
  exact ⟨by positivity,by positivity,by positivity⟩

include a v in
theorem uniform (f : fixedPin D C B J R q l) (b : Moving.Top N t)
    (k : D.Idle h u) (p : ∀ z ∈ D.cut, u z = 0) (z : I × X) :
    u z ^ 2 ≤ pointLoss B j R r t K low * D.bareWork u := by
  obtain ⟨x,m,w⟩ := f
  have g : (D.i₀,x) ∉ D.unmarked := disjoint_left.mp (dead_disjoint ..) m
  have y := (a.direct v u g w).trans (expenses v u C B j R r k x)
  have p₀ := p (D.i₀,x) (mem_union_left _ m)
  rw [p₀,zero_sub,neg_sq] at y
  have q₀ : 0 ≤ Moving.resistanceLoss t := by unfold Moving.resistanceLoss; positivity
  have o := (Moving.resistance C (D.potentialAt u ∘ s) b z.2 x).trans
    (mul_le_mul_of_nonneg_left (a.grid u v k) q₀)
  simp only [comp_apply] at o
  obtain ⟨h₁,h₂,h₃⟩ := losses B j R r t v.bound v.positive
  have d := D.bare_nonneg u
  by_cases i : z ∈ D.unmarked
  · rw [p z (mem_union_right D.P i),zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg h₃ d
  have l := expenses v u C B j R r k z.2
  unfold pointLoss
  rcases a.reduce v u p i with e | ⟨_,e⟩
  · have h := three_sq (u z) 0 (D.potentialAt u (s z.2)) (D.potentialAt u (s x))
    rw [sub_zero,sub_zero] at h
    linarith only [h,e,l,y,o]
  linarith only [e,l,mul_nonneg h₁ d,mul_nonneg q₀ (mul_nonneg h₂ d)]

end Layout
end Probe
end Gap

end PD3
