module

public import PD3.Approximate
public import PD3.PairIdentity
public import PD3.MatchedMoments
public import PD3.RankedLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Simplex

variable {i k : ℕ}

open Toth34

def finite (s : ℝ) (n : ℕ) (ω : Ω) : Space :=
  ⟨share s n ω,share_nonneg s n ω,share_anti s n ω,share_partial s n ω⟩

def rankedPD (s : ℝ) (u : Sticks) : Space := by
  refine ⟨fun i => theta 3 s * pd u i,
    fun i => mul_nonneg (theta_unit s).1 (pd_nonneg ..),
    fun i j h => mul_le_mul_of_nonneg_left (pd_anti u h) (theta_unit s).1,?_⟩
  intro j
  rw [← mul_sum]
  exact (mul_le_of_le_one_right (theta_unit s).1
    (((pd_summable u).sum_le_tsum _ (fun i _ => pd_nonneg u i)).trans
      (pd_le u))).trans (theta_unit s).2

theorem measurable_finite (s : ℝ) (n : ℕ) : Measurable (finite s n) :=
  by
    apply Measurable.subtype_mk
    exact Measurable.of_eval fun i => share_meas s n i

theorem measurable_rankedPD (s : ℝ) : Measurable (rankedPD s) :=
  by
    apply Measurable.subtype_mk
    exact Measurable.of_eval fun i => (measurable_pd_eval i).const_mul (theta 3 s)

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {F : Y → Space} {s : ℝ} {f g : C(Space,ℝ)}

theorem eval_int (h : Measurable F) (g : C(Space,ℝ)) :
    Integrable (fun y => g (F y)) μ :=
  (integrable_const ‖g‖).mono' (g.continuous.measurable.comp h).aestronglyMeasurable
    (Eventually.of_forall fun y => g.norm_coe_le_norm (F y))

theorem eval_diff (μ : Measure Y) [IsProbabilityMeasure μ] (h : Measurable F)
    (g f : C(Space,ℝ)) :
    |(∫ y, g (F y) ∂μ) - ∫ y, f (F y) ∂μ| ≤ ‖g-f‖ := by
  rw [← integral_sub (eval_int h g) (eval_int h f)]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono ((eval_int h g).sub (eval_int h f)).abs
      (integrable_const ‖g-f‖) (fun y => ?_)).trans_eq ?_)
  · rw [← Real.norm_eq_abs]
    exact (g-f).norm_coe_le_norm _
  simp

def Pass (s : ℝ) (f : C(Space,ℝ)) :=
  Tendsto (fun n => ∫ ω, f (finite s n ω) ∂law 3 s) atTop
    (𝓝 (∫ u, f (rankedPD s u) ∂sticks))

theorem Pass.smul (h : Pass s f) (r : ℝ) : Pass s (r • f) := by
  simp only [Pass,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
  exact Tendsto.const_mul r h

theorem Pass.add (p : Pass s f) (q : Pass s g) : Pass s (f+g) := by
  unfold Pass
  simp only [ContinuousMap.add_apply,
    integral_add (eval_int (measurable_rankedPD s) f) (eval_int (measurable_rankedPD s) g),
    integral_add (eval_int (measurable_finite s _) f) (eval_int (measurable_finite s _) g)]
  exact Tendsto.add p q

theorem passage (h : ∀ (I : Type) [Fintype I] [DecidableEq I] (d : I → ℕ), Pass s (mon d))
    (f : C(Space,ℝ)) : Pass s f := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨g,t,gf⟩ := approximate (Pass s) (fun _ => Pass.smul)
    (fun _ _ => Pass.add) h f (show 0 < ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp t (ε/3) (by positivity)] with n hn
  have a := eval_diff (law 3 s) (measurable_finite s n) g f
  have b := eval_diff sticks (measurable_rankedPD s) g f
  rw [Real.dist_eq] at hn ⊢
  rw [abs_lt] at hn ⊢
  rw [abs_le] at a b
  constructor <;> linarith only [hn,a,b,gf]

theorem every_test : ∀ᶠ s : ℝ in atTop, ∀ f : C(Space,ℝ), Pass s f := by
  filter_upwards [Ewens.matching] with s h
  apply passage
  intro I _ _ d
  simp only [Pass,mon_apply,finite,rankedPD]
  exact h I (fun i => d i+2) (fun i => Nat.le_add_left ..)

end Simplex

open scoped BoundedContinuousFunction

/-- Convergence in distribution of every fixed collection of ranks in
dimension three. There is no conditioning on a long cycle at the origin. -/
theorem ranked_exact : ∀ᶠ s : ℝ in atTop, Ranked s := by
  filter_upwards [Simplex.every_test] with s h
  intro k φ
  let g : C(Simplex.Space,ℝ) :=
    ⟨fun x => φ (fun i => x.val i.val),φ.continuous.comp
      (continuous_pi fun i => (continuous_apply i.val).comp continuous_subtype_val)⟩
  exact h g

/-- One finite threshold works for every integer side, all fixed ranks,
the prescribed mass with its additive offset, and the pair probability. -/
theorem ranked_and_mass :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      Construction 3 s ∧ 0 < theta 3 s ∧ Ranked s ∧
      Tendsto (pairProb 3 s) atTop (𝓝 (theta 3 s ^ 2 / 2)) ∧
      MassLimit s ∧ NoMiddle s := by
  obtain ⟨a,ha,u⟩ := pair_and_mass
  obtain ⟨b,v⟩ := eventually_atTop.mp ranked_exact
  refine ⟨max a b,ha.trans_le (le_max_left ..),?_⟩
  intro s hs
  obtain ⟨k,l⟩ := max_le_iff.mp hs
  obtain ⟨c,t,w⟩ := u s k
  exact ⟨c,t,v s l,w⟩

end PD3
