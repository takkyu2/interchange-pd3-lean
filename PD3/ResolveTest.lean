module

public import PD3.TrueTrial

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
open Separation
variable {A : ℝ}

def drawMean (I : Type) [Fintype I] [DecidableEq I] (n : ℕ)
    (g : Ω → (I → Point 3 n) → ℝ) (ω : Ω) :=
  (batch I (Point 3 n)).E (g ω)

theorem resolve_point [Nonempty I] {g w : Ω → (I → Point 3 n) → ℝ}
    (a : 0 < η) (b : (r:ℝ)/V n ≤ η) (c : 0 ≤ A)
    (d : ∀ y, |g ω y| ≤ 2) (e : ∀ y, 0 ≤ w ω y)
    (f : ∀ y, resolved s n r k η ω y →
      |g ω y| ≤ A * samplingError s n r ω y + w ω y) :
    |drawMean I n g ω| ≤ 2 * crowd s k η n ω +
      (A + 2 / min 1 η) * Marks.budget I s n r ω + drawMean I n w ω := by
  have p : 0 < min 1 η := lt_min zero_lt_one a
  have v (y : I → Point 3 n) : |g ω y| ≤ 2 * crowd s k η n ω +
      (A + 2 / min 1 η) * samplingError s n r ω y + w ω y := by
    have u : 0 ≤ samplingError s n r ω y := sampling_nn
    have t := e y
    have q : 0 ≤ crowd s k η n ω := (ind_mem _).1
    by_cases z : spaced k η (share s n ω)
    · by_cases h : samplingError s n r ω y < min 1 η
      · refine (f y ⟨z,b,h⟩).trans (add_le_add ?_ le_rfl)
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) u).trans
          (le_add_of_nonneg_left (by positivity))
      have l := mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ 2 / min 1 η by positivity)
      rw [div_mul_cancel₀ _ p.ne'] at l
      linarith only [l,d y,t,mul_nonneg c u,q]
    rw [crowd,ind_true z]
    exact (d y).trans (by rw [mul_one]; exact
      (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right t))
  have u := abs_mean (batch I (Point 3 n)) v
  simp only [Law.add,Law.const_mul,Law.const] at u
  exact u.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sampling_mean s n r ω) (by positivity))) le_rfl)


theorem resolve_integral [Nonempty I] {g w : Ω → (I → Point 3 n) → ℝ}
    (a : 0 < η) (b : (r:ℝ)/V n ≤ η) (c : 0 ≤ A)
    (d : ∀ ω y, |g ω y| ≤ 2) (e : ∀ ω y, 0 ≤ w ω y)
    (f : ∀ ω y, resolved s n r k η ω y →
      |g ω y| ≤ A * samplingError s n r ω y + w ω y)
    (gi : Integrable (drawMean I n g) (law 3 s))
    (wi : Integrable (drawMean I n w) (law 3 s)) :
    |∫ ω, drawMean I n g ω ∂law 3 s| ≤ 2 * (∫ ω, crowd s k η n ω ∂law 3 s) +
      (A + 2 / min 1 η) * (∫ ω, Marks.budget I s n r ω ∂law 3 s) +
      ∫ ω, drawMean I n w ω ∂law 3 s := by
  have p := (crowd_int s k η n).const_mul 2
  have q := (budget_formula I s n r).1.const_mul (A + 2/min 1 η)
  have t : Integrable (fun ω => 2*crowd s k η n ω +
      (A + 2 / min 1 η) * Marks.budget I s n r ω) (law 3 s) := p.add q
  rw [← integral_const_mul,← integral_const_mul,← integral_add p q,← integral_add t wi]
  exact (abs_integral_le_integral_abs ..).trans
    (integral_mono gi.abs ((p.add q).add wi) fun ω => resolve_point a b c (d ω) (e ω) (f ω))

def budgetAvg (s : ℝ) (R J : ℕ → ℕ) (n : ℕ) :=
  ∫ ω, Marks.budget (Fin (J n)) s n (R n) ω ∂law 3 s

theorem resolve_zero {J : ℕ → ℕ} {U W F : ℕ → ℝ}
    (a : Ranked s) (b : 0 < theta 3 s) (p : admissible m R)
    (bu : Tendsto (budgetAvg s R J) atTop (𝓝 0))
    (au : Tendsto (fun n => U n * budgetAvg s R J n) atTop (𝓝 0))
    (w : Tendsto W atTop (𝓝 0)) (k : ℕ)
    (e : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (R n:ℝ) / V n ≤ η →
      |F n| ≤ 2 * (∫ ω, crowd s k η n ω ∂law 3 s) +
        (U n + 2/min 1 η) * budgetAvg s R J n + W n) :
    Tendsto F atTop (𝓝 0) := by
  have h : PowerDecay (fun n => (R n:ℝ)/V n) := by
    refine ratio_small p.1 ?_
    filter_upwards [p.2] with n g
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : R n ≤ 2 * R n) _)).trans g.2
  refine Metric.tendsto_nhds.mpr fun ε εp => ?_
  obtain ⟨η,hη,y⟩ := rank_separation a b k (show 0 < ε/4 by positivity)
  have t := (au.add (bu.const_mul (2/min 1 η))).add w
  simp only [mul_zero,zero_add] at t
  filter_upwards [y,e η hη,h.limit.eventually (ge_mem_nhds hη),
    t.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with n g j v r
  rw [Real.dist_eq,sub_zero]
  have u := j v
  rw [add_mul] at u
  linarith only [g,u,r]


end Blocks

end PD3
