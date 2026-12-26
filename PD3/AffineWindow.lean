module

public import PD3.CumulativeLaw

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind
variable {k j q n : ℕ} {t u v d a b η H L x y : ℝ} {P : ℝ → Prop}

/-- The departure from triangular density, expressed only in physical observables. -/
def tiltCost (s : ℝ) (n : ℕ) := 6*firstWind s n - 2*totalWind s n

def windowError (s a b : ℝ) (n : ℕ) :=
  (∫ ω, window s a b n ω ∂law 3 s) - 2*totalWind s n*windowFactor a b

def skew (a b : ℝ) := b^2-a^2-(b-a)

theorem affine_window :
    ∀ᶠ s : ℝ in atTop, ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      LogNegligible (fun n => windowError s a b n - tiltCost s n * skew a b) := by
  filter_upwards [cumulative,eventually_gt_atTop 0] with s h hs
  intro a b u y v
  have g := h b (u.trans_le y) v (fun x => x ≤ b) ⟨fun _ l => l.le,fun _ l => l⟩
  have w := h a u (y.trans_lt v) (fun x => x < a) ⟨fun _ l => l,fun _ l => l.le⟩
  refine (g.sub w).congr (Eventually.of_forall fun n => ?_)
  rw [windowError,← initial_difference hs y]
  unfold discrepancy tiltCost windowFactor skew firstTerm massTerm
  ring

theorem symmetric_window :
    ∀ᶠ s : ℝ in atTop, ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → a+b=1 →
      LogNegligible (windowError s a b) := by
  filter_upwards [affine_window] with s h
  intro a b x z y v
  have e : skew a b = 0 := by
    unfold skew
    rw [show b^2-a^2 = (b-a)*(a+b) by ring,v,mul_one,sub_self]
  simpa only [e,mul_zero,sub_zero] using h a b x z y

theorem affine_iff :
    ∀ᶠ s : ℝ in atTop, ∀ a b : ℝ, 0 < a → a < b → b < 1 → a+b ≠ 1 →
      (Tendsto (windowError s a b) atTop (𝓝 0) ↔
        Tendsto (tiltCost s) atTop (𝓝 0)) := by
  filter_upwards [affine_window] with s h
  intro a b x z y v
  have e := (h a b x z.le y).limit
  have g : skew a b ≠ 0 := by
    rw [show skew a b = (b-a)*(a+b-1) by unfold skew; ring]
    exact mul_ne_zero (sub_ne_zero.mpr z.ne') (sub_ne_zero.mpr v)
  constructor
  · intro q
    have t := (q.sub e).div_const (skew a b)
    simp only [sub_sub_cancel,mul_div_cancel_right₀ _ g,sub_zero,zero_div] at t
    exact t
  intro q
  have t := e.add (q.mul_const (skew a b))
  simp only [sub_add_cancel,zero_mul,add_zero] at t
  exact t

theorem finite_window_iff :
    ∀ᶠ s : ℝ in atTop, FiniteWindow s ↔ Tendsto (tiltCost s) atTop (𝓝 0) := by
  filter_upwards [affine_iff,symmetric_window] with s h w
  constructor
  · intro q
    exact (h (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
      (q _ _ (by norm_num) (by norm_num) (by norm_num))
  intro l a b x z y
  by_cases e : a+b = 1
  · exact (w a b x z.le y e).limit
  exact (h a b x z y e).mpr l

end Marks

end PD3
