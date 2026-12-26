module

public import PD3.StickMoment
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

theorem measurable_pd_eval (i : ℕ) : Measurable (fun u => pd u i) :=
  (measurable_pi_apply _).comp pd_measurable

theorem pd_dom_integral {F : ℕ → Sticks → ℝ}
    (hm : ∀ i, Measurable (F i)) (hd : ∀ i u, |F i u| ≤ pd u i) (f : Sticks → ℝ)
    (h : ∀ u, HasSum (fun i => F i u) (f u)) :
    HasSum (fun i => ∫ u, F i u ∂sticks) (∫ u, f u ∂sticks) := by
  refine hasSum_integral_of_dominated_convergence (fun i u => pd u i)
    (fun i => (hm i).aestronglyMeasurable) (fun i => Eventually.of_forall (hd i))
    (Eventually.of_forall pd_summable) ?_ (Eventually.of_forall h)
  exact (integrable_const (1:ℝ)).congr (by filter_upwards [pd_mass] with u hu using hu.tsum_eq.symm)

theorem pd_means {k : ℕ} (hk : 0 < k) :
    HasSum (fun i => ∫ u, pd u i ^ k ∂sticks) (1 / (k:ℝ)) := by
  rw [← power_mean hk]
  refine pd_dom_integral (F := fun i u => pd u i ^ k)
    (fun i => (measurable_pd_eval i).pow_const _) ?_ _ (fun u => pd_power u hk)
  intro i u
  rw [abs_of_nonneg (pow_nonneg (pd_nonneg ..) _)]
  exact pow_le_of_le_one (pd_nonneg ..) (pd_unit ..) hk.ne'

theorem pd_integrable (i k : ℕ) : Integrable (fun u => pd u i ^ k) sticks :=
  unit_integrable ((measurable_pd_eval _).pow_const _) fun _u =>
    bounded_pow ⟨pd_nonneg ..,pd_unit ..⟩ _

theorem uniform_cross :
    (∫ t : unitInterval, (t:ℝ)^2 * (1 - (t:ℝ))^2) = 1 / 30 := by
  have h (k : ℕ) : Integrable (fun t : unitInterval => (t:ℝ)^k) volume :=
    unit_integrable (by fun_prop) (fun t => bounded_pow t.property k)
  have e : (fun t : unitInterval => (t:ℝ)^2 * (1 - (t:ℝ))^2) =
      fun t : unitInterval => (t:ℝ)^2 - 2*(t:ℝ)^3 + (t:ℝ)^4 := by ext; ring
  rw [e,integral_add (f := fun t : unitInterval => (t:ℝ)^2 - 2*(t:ℝ)^3) ((h 2).sub ((h 3).const_mul 2)) (h 4),
    integral_sub (h 2) ((h 3).const_mul 2),integral_const_mul,uniform_pow,uniform_pow,uniform_pow]
  norm_num

theorem power_sq_integrable : Integrable (fun u => (powerMass 2 u)^2) sticks :=
  unit_integrable ((power_meas _).pow_const _) fun u =>
    bounded_pow (power_unit (by decide) u) _

theorem power_sq_mean : (∫ u, (powerMass 2 u)^2 ∂sticks) = 7 / 24 := by
  let F := fun t : unitInterval => (t:ℝ)^2 * (1 - (t:ℝ))^2
  let G := fun t : unitInterval => (1 - (t:ℝ))^4
  let f := fun u : Sticks => F (u 0) * powerMass 2 (rest u)
  let g := fun u : Sticks => G (u 0) * (powerMass 2 (rest u))^2
  have hm : Measurable F := by unfold F; fun_prop
  have gm : Measurable G := by unfold G; fun_prop
  have h : Integrable f sticks := unit_integrable
    ((hm.comp (measurable_pi_apply 0)).mul ((power_meas 2).comp measurable_rest))
    fun u => bounded_mul (bounded_mul (bounded_pow (u 0).property 2)
      (bounded_pow (bounded_one_sub (u 0).property) 2)) (power_unit (by decide) _)
  have j : Integrable g sticks := unit_integrable
    ((gm.comp (measurable_pi_apply 0)).mul
      (((power_meas 2).comp measurable_rest).pow_const 2))
    fun u => bounded_mul (bounded_pow (bounded_one_sub (u 0).property) 4)
      (bounded_pow (power_unit (by decide) _) 2)
  have u : (∫ t, f t ∂sticks) = (1/30)*(1/2) := by
    rw [show (∫ t, f t ∂sticks) = _ from split_expect F (powerMass 2) hm (power_meas _),
      power_mean (by decide : 0 < 2)]
    rw [show (∫ t, F t) = 1/30 from uniform_cross]
    norm_num
  let y := ∫ t, (powerMass 2 t)^2 ∂sticks
  have v : (∫ t, g t ∂sticks) = (1/5)*y := by
    rw [show (∫ t, g t ∂sticks) = _ from split_expect G (fun a => (powerMass 2 a)^2)
      gm ((power_meas 2).pow_const 2)]
    rw [show (∫ t, G t) = _ from uniform_residual_pow 4]
    norm_num [y]
  have eq : y = (1/5) + 2*((1/30)*(1/2)) + (1/5)*y := by
    calc
      _ = ∫ t, (t 0:ℝ)^4 + 2*f t + g t ∂sticks := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [f,g,F,G]
        rw [power_rec (by decide : 0 < 2)]
        ring
      _ = _ := by
        rw [integral_add (f := fun t : Sticks => (t 0:ℝ)^4 + 2*f t) ((head_pow_integrable 4).add (h.const_mul 2)) j,
          integral_add (head_pow_integrable 4) (h.const_mul 2),integral_const_mul,u,v,head_pow]
        norm_num
  change y = _
  linarith only [eq]

theorem pd_moments :
    (∫ u, (∑' i, pd u i ^ 2) ∂sticks) = 1/2 ∧
    (∫ u, (∑' i, pd u i ^ 3) ∂sticks) = 1/3 ∧
    (∫ u, (∑' i, pd u i ^ 2)^2 ∂sticks) = 7/24 := by
  simp_rw [fun u => (pd_power u (by decide : 0 < 2)).tsum_eq,
    fun u => (pd_power u (by decide : 0 < 3)).tsum_eq]
  exact ⟨by simpa using power_mean (by decide : 0 < 2),
    by simpa using power_mean (by decide : 0 < 3),power_sq_mean⟩

end PD3
