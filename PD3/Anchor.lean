module

public import PD3.ModeDual
public import PD3.TentEnergy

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

variable {d : ℕ} {W : Finset X}

def anchorLoss (B j R r t : ℕ) (K low : ℝ) :=
  2 * sampleCost B j R r t K low + 4608 * spatialLoss B j R r K low

theorem anchor_nonneg (B j R r t : ℕ) (z : 0 < low) (p : 0 ≤ K) :
    0 ≤ anchorLoss B j R r t K low := by
  have := sampleCost_nonneg B j R r t z p
  have := (losses B j R r t p z).2.1
  unfold anchorLoss
  positivity

include a v

theorem anchors (m : Moving.Top N t) (k : D.Idle h u) (p : ∀ z ∈ D.cut, u z = 0)
    (g : Spans G d W) (b : W.Nonempty) (y : W ⊆ insert D.x D.A) (e : r ≤ d)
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
      exact ⟨_,rfl,disjoint_left.mp (dead_disjoint ..) m,b,(p _ (mem_union_left _ m)).symm⟩)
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
end Probe
end Gap

end PD3
