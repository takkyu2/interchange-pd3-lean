module

public import PD3.SurveyContact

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

include a v in
theorem sample_square (m : Moving.Top N t) (k : D.Idle h u)
    {p : ℕ → X} (e : Moving.Thin G (range d) p (2*r+7)) {c : ℝ}
    (y : ∀ i ∈ range d, ∃ z : I × X, z.2 = p i ∧ z ∉ D.hiddenRows ∧
      ¬blocked C B J R (D.cloud G R q l) (p i) ∧ c = u z) :
    ∑ i ∈ range d, (c - Moving.level C (D.potentialAt u ∘ s) t (p i))^2 ≤
      sampleCost B j R r t K low * D.bareWork u := by
  let f := D.potentialAt u ∘ s
  let g := Moving.level C f t
  let E := D.expense G B j R r l u
  have e₀ (i) (hi : i ∈ range d) :
      (c-g (p i))^2 ≤ 2*E (p i) + 2*(f (p i) - g (p i))^2 := by
    obtain ⟨z,u₁,alive,h₀,same⟩ := y i hi
    have r : (c-f (p i))^2 ≤ E (p i) := by
      rw [same,← u₁]
      exact a.direct v u alive (by rwa [u₁])
    linarith only [r,sq_nonneg (c-f (p i)-(f (p i)-g (p i)))]
  have e₁ := Moving.mult e p (H := 0) (fun i _ => (G.self _).le) E
    (fun _ => D.expense_nonneg ..)
  rw [Nat.cast_zero,zero_add,mul_one] at e₁
  have e₂ := e₁.trans (mul_le_mul_of_nonneg_left (expense_bound u v C B j R r k) (by positivity))
  have e₃ : ∑ i ∈ range d, (f (p i)-g (p i))^2 ≤
      (t:ℝ)^2*(144*((2*r+7:ℕ):ℝ)*(spatialLoss B j R r K low * D.bareWork u)) :=
    (Moving.capacity C f m.1 e).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (a.grid u v k) (by positivity)) (by positivity))
  refine (sum_le_sum e₀).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sampleCost]
  linarith only [e₂,e₃]

include a v

theorem anchors (m : Moving.Top N t) (k : D.Idle h u) (p : ∀ z ∈ D.stops, u z = 0)
    (g : Spans G d W) (b : W.Nonempty) (y : W ⊆ insert D.x D.A) (unread : ∀ x ∈ W, (D.i₀,x) ∉ D.chosen) (e : r ≤ d)
    (n : d ≤ N) (x : X) :
    d * Moving.level C (D.potentialAt u ∘ s) t x ^ 2 ≤
      anchorLoss B j R r t K low * D.bareWork u := by
  let f := D.potentialAt u ∘ s
  let L := Moving.level C f t
  obtain ⟨z,hz⟩ := b
  obtain ⟨w,w₁,w₂⟩ := Moving.shells C a.avoid g e hz
  have d₁ : ∑ i ∈ range d, L (w i)^2 ≤ sampleCost B j R r t K low * D.bareWork u := by
    have q := a.sample_square v u m k w₁ (c := 0) (by
      intro i hi
      obtain ⟨a,b⟩ := w₂ i hi
      have m : (D.i₀,w i) ∈ D.P := (in_face ..).mpr ⟨rfl,y a⟩
      have ny : (D.i₀,w i) ∉ D.hiddenRows := by
        intro p₀
        apply unread _ a
        rw [← screen_root (π := D.truePerm) D.choice]
        exact mem_inter.mpr ⟨m,p₀⟩
      exact ⟨_,rfl,ny,b,(p _ (mem_union_left _ m)).symm⟩)
    simpa only [zero_sub,neg_sq] using q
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
  have j₁ (i) : L x ^ 2 ≤ 2*L (w i)^2 + 2*(L x - L (w i))^2 := by
    linarith only [sq_nonneg (L x - 2*L (w i))]
  have y₁ := sum_le_sum (s := range d) fun i _ => j₁ i
  rw [sum_const,nsmul_eq_mul,card_range,sum_add_distrib,← mul_sum,← mul_sum] at y₁
  change d * L x ^ 2 ≤ _
  unfold anchorLoss
  linarith only [d₁,d₂,y₁]

end Layout

end Survey
end Gap

end PD3
