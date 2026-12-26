module

public import PD3.SurveyAnchor
public import PD3.HighSites

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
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

include a v

theorem span_mean (m : Moving.Top N t) (k : D.Idle h u) (c : ℝ)
    (g : Spans G d W) (b : W.Nonempty)
    (live : ∀ x ∈ W, ∃ i, (i,x) ∉ D.hiddenRows ∧ c = u (i,x))
    (e : r ≤ d) (n : d ≤ N) (x : X) :
    d * (c - Moving.level C (D.potentialAt u ∘ s) t x) ^ 2 ≤
      anchorLoss B j R r t K low * D.bareWork u := by
  let f := D.potentialAt u ∘ s
  let L := Moving.level C f t
  obtain ⟨z,hz⟩ := b
  obtain ⟨w,w₁,w₂⟩ := Moving.shells C a.avoid g e hz
  have d₁ : ∑ i ∈ range d, (c-L (w i))^2 ≤ sampleCost B j R r t K low * D.bareWork u := by
    refine a.sample_square v u m k w₁ ?_
    intro i hi
    obtain ⟨l,m⟩ := w₂ i hi
    obtain ⟨j,e,z⟩ := live _ l
    exact ⟨(j,w i),rfl,e,m,z⟩
  have d₂ : ∑ i ∈ range d, (L x - L (w i))^2 ≤
      2304 * (spatialLoss B j R r K low * D.bareWork u) := by
    refine (sum_le_card_nsmul _ _ _ (fun i _ => Moving.top_compare C f m x (w i))).trans ?_
    have l := G.nonneg ∅ f
    have c : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt m.1
    rw [card_range,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ N by exact_mod_cast n)
      (by positivity : (0:ℝ) ≤ 2304*G.energy ∅ f/N)).trans ?_
    rw [mul_div_cancel₀ _ c.ne']
    exact mul_le_mul_of_nonneg_left (a.grid u v k) (by norm_num)
  have j₁ (i) : (c - L x) ^ 2 ≤ 2*(c - L (w i))^2 + 2*(L x - L (w i))^2 := by
    linarith only [sq_nonneg (L x + c - 2*L (w i))]
  have y₁ := sum_le_sum (s := range d) fun i _ => j₁ i
  rw [sum_const,nsmul_eq_mul,card_range,sum_add_distrib,← mul_sum,← mul_sum] at y₁
  change d * (c - L x) ^ 2 ≤ _
  unfold anchorLoss
  linarith only [d₁,d₂,y₁]

theorem span_gap (m : Moving.Top N t) (k : D.Idle h u) {c : ℝ}
    (g : Spans G d W) (b : W.Nonempty)
    (live : ∀ x ∈ W, ∃ i, (i,x) ∉ D.hiddenRows ∧ c = u (i,x))
    {U : Finset X} (g' : Spans G d U) (b' : U.Nonempty)
    (star : ∀ x ∈ U, ∃ i, (i,x) ∉ D.hiddenRows ∧ 0 = u (i,x))
    (e : r ≤ d) (n : d ≤ N) :
    d * c^2 ≤ 4 * anchorLoss B j R r t K low * D.bareWork u := by
  have w := a.span_mean v u m k c g b live e n D.x
  have y := a.span_mean v u m k 0 g' b' star e n D.x
  have l := mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
    (sq_nonneg (c-2*Moving.level C (D.potentialAt u ∘ s) t D.x))
  linarith only [w,y,l]

end Layout
end Survey
end Gap

end PD3
