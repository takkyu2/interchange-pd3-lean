module

public import PD3.TopMass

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


variable {b : ℝ} {x y : I × X} {d : ℕ}

def sampleCost (B j R r t : ℕ) (K low : ℝ) :=
  2 * ((2*r+7:ℕ):ℝ) * (siteCost B j R r K low +
    144*t^2*spatialLoss B j R r K low)

theorem sampleCost_nonneg (B j R r t : ℕ) (z : 0 < low) (p : 0 ≤ K) :
    0 ≤ sampleCost B j R r t K low := by
  obtain ⟨a,b,_⟩ := losses B j R r t p z
  unfold sampleCost
  positivity

include a v in
theorem sample_square (m : Moving.Top N t) (k : D.Idle h u)
    {p : ℕ → X} (e : Moving.Thin G (range d) p (2*r+7)) {c : ℝ}
    (y : ∀ i ∈ range d, ∃ z : I × X, z.2 = p i ∧ z ∉ D.unmarked ∧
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

end Layout
end Probe
end Gap

end PD3
