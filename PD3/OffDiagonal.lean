module

public import PD3.SampleCost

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

def farCost (B j R r t : ℕ) (K low : ℝ) :=
  2*heightCost r + 8*sampleCost B j R r t K low

theorem farCost_nonneg (B j R r t : ℕ) (z : 0 < low) (p : 0 ≤ K) :
    0 ≤ farCost B j R r t K low := by
  have := sampleCost_nonneg B j R r t z p
  unfold farCost heightCost size
  positivity

include a v in
theorem far_bound (m : Moving.Top N t)
    (w : r ≤ d) (u : 2*d < G.dist x.2 y.2) :
    d * D.damp (rate N) y x ≤ farCost B j R r t K low := by
  let c := D.damp (rate N) y x
  let f := fun z => min c (D.damp (rate N) y z)
  have n : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt m.1
  have b := rate_nonneg N
  have k := sampleCost_nonneg B j R r t v.positive v.bound
  have h : 0 ≤ heightCost r := by unfold heightCost size; positivity
  have e : 0 ≤ c := Damped.nonneg (D.bare_grounded v.active) b _ _ _
  change d*c ≤ _
  unfold farCost
  by_cases l : (N:ℝ)*c ≤ 2*heightCost r
  · have q := C.diameter x.2 y.2
    have t : (d:ℝ) ≤ N := by exact_mod_cast (show d ≤ N by omega)
    exact ((mul_le_mul_of_nonneg_right t e).trans l).trans (le_add_of_nonneg_right (by positivity))
  have p : 0 < c := lt_of_le_of_ne e fun g => l (by rw [← g,mul_zero]; positivity)
  obtain ⟨g,t₁,t₂⟩ := a.sample v b p w u
  let M := Moving.level C (D.potentialAt f ∘ s) t
  have s₀ : ∑ i ∈ range d, (c-M (g i))^2 ≤
      sampleCost B j R r t K low * (2*c) := by
    refine (a.sample_square v f m (v.damp_min b y c) t₁ ?_).trans
      (mul_le_mul_of_nonneg_left (truncation (D.bare_grounded v.active) b _ _ e) k)
    intro i hi
    obtain ⟨z,j,l,n,o⟩ := t₂ i hi
    exact ⟨z,j,l,n,(min_eq_left o).symm⟩
  have q (i : ℕ) : (c/2)^2 ≤ (c - M (g i))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    apply le_of_mul_le_mul_left _ n
    have h : N * M (g i) ≤ heightCost r := a.top_mass v m y c e (g i)
    linarith only [h,l]
  have z := (sum_le_sum (s := range d) fun i _ => q i).trans s₀
  rw [sum_const,card_range,nsmul_eq_mul] at z
  apply le_add_of_nonneg_of_le (by positivity)
  apply le_of_mul_le_mul_right _ p
  linarith only [z]

/-- Inverse-distance upper bound, valid for all time layers including
inactive ones. The rate is applied once per period. -/
def greenCost (B j R r t : ℕ) (K low : ℝ) :=
  (2*(r:ℝ)+3)*(2*pointLoss B j R r t K low) + 2*farCost B j R r t K low

include a v in
theorem decay (m : Moving.Top N t) (p : fixedPin D C B J R q l)
    (x y : I × X) :
    ((G.dist x.2 y.2:ℝ)+1)*D.damp (rate N) y x ≤ greenCost B j R r t K low := by
  let c := D.damp (rate N) y x
  let d := (G.dist x.2 y.2 - 1)/2
  have e : 0 ≤ c := Damped.nonneg (D.bare_grounded v.active) (rate_nonneg N) _ _ _
  have f : c ≤ 2*pointLoss B j R r t K low := a.damping_bound v p m (rate_nonneg N) x y
  have t₀ := farCost_nonneg B j R r t v.positive v.bound
  have z := mul_le_mul_of_nonneg_left f (show 0 ≤ 2*(r:ℝ)+3 by positivity)
  change _ * c ≤ _
  unfold greenCost
  by_cases g : r ≤ d
  · have := a.inner
    have := a.outer
    have w : 2*d < G.dist x.2 y.2 := by unfold d at *; omega
    have h : ((G.dist x.2 y.2:ℝ)+1) ≤ (2*r+3:ℝ)+2*d := by
      exact_mod_cast (show G.dist x.2 y.2 + 1 ≤ (2*r+3)+2*d by unfold d; omega)
    have y₀ : d*c ≤ farCost B j R r t K low := a.far_bound v m g w
    linarith only [z,y₀,mul_le_mul_of_nonneg_right h e]
  have h : ((G.dist x.2 y.2:ℝ)+1) ≤ (2*r+3:ℝ) := by
    exact_mod_cast (show G.dist x.2 y.2 + 1 ≤ 2*r+3 by unfold d at g; omega)
  exact ((mul_le_mul_of_nonneg_right h e).trans z).trans (le_add_of_nonneg_right (by positivity))

end Layout
end Probe
end Gap

end PD3
