module

public import PD3.TopFourier

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real Stein Marks Blocks VectorOrder Gap Gap.Wind
variable {θ K c s : ℝ} {v w : R3} {k n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {ρ : Equiv.Perm I} {b : I → R3}


open PD3.Normal
open scoped BoundedContinuousFunction


def Top (s K : ℝ) :=
  ∀ φ : (ℝ × R3) →ᵇ ℝ,
    Tendsto (fun n => ∫ ω, φ (share s n ω 0,terminal s n ω 0) ∂law 3 s) atTop
      (𝓝 (∫ z, φ (theta 3 s * pd z.1 0,bridge K (pd z.1) z.2 0 1) ∂target))

def Match (s K : ℝ) (v : R3) :=
  Tendsto (fun n => ∫ ω, visible s (strength K v) v n ω ∂law 3 s) atTop (𝓝 0)

theorem top_of (h : RankedEnds s K) : Top s K := by
  intro φ
  exact h 1 (φ.compContinuous ⟨fun f => f 0,continuous_apply _⟩)

def proj (K : ℝ) (v : R3) (u : Sticks) (w : Noise) := scalar v (bridge K (pd u) w 0 1)

theorem proj_int (K : ℝ) (v : R3) (u : Sticks) :
    Integrable (fun w => cos (proj K v u w)) wiener := by
  have z : Continuous (fun w => cos (proj K v u w)) := by
    simp only [proj,scalar,bridge,incr,ContinuousMap.coe_mk]
    fun_prop
  exact (integrable_const (1:ℝ)).mono' z.aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [norm_eq_abs]; exact abs_cos_le_one _)

theorem top_gaussian (h : 0 ≤ K) (p : 0 < θ) {u : Sticks} (m : HasSum (pd u) 1) (v : R3) :
    (∫ w, cos (proj K v u w) ∂wiener) = shrink θ (strength K v) (θ*pd u 0) := by
  have z := end_projection h (pd_nonneg u) m (tone v) 0
  simp only [Fin.sum_univ_one,add_zero,cos_zero,mul_one,bridgeQuad,ite_true,tone,isotropic] at z
  have e : (pd u 0 - pd u 0 * pd u 0) * (K * scalar v v) =
      spread θ (θ * pd u 0) * strength K v := by
    rw [strength,spread_scale p ⟨pd_nonneg ..,pd_unit ..⟩]
    ring
  rw [shrink,damp,max_eq_left (mul_nonneg (spread_bounds ..).1 (strength_nn h v)),← e]
  exact z

theorem contrast_zero (h : 0 ≤ K) (p : 0 < θ) {u : Sticks} (m : HasSum (pd u) 1) (v : R3) :
    (∫ w, contrast (shrink θ (strength K v) (θ*pd u 0)) (proj K v u w) ∂wiener) = 0 := by
  let t := shrink θ (strength K v) (θ*pd u 0)
  have a : (∫ w, cos (proj K (boost v) u w) ∂wiener) = t^2 := by
    rw [top_gaussian h p m,boost_strength,shrink,mul_left_comm _ 2,twice_damp]; rfl
  have b : (∫ w, cos (proj K v u w) ∂wiener) = t := top_gaussian h p m v
  have c (w : Noise) : √2 * proj K v u w = proj K (boost v) u w := (boost_scalar ..).symm
  have i := proj_int K (boost v) u
  have j := (proj_int K v u).const_mul (2*t)
  have d : Integrable (fun w => cos (proj K (boost v) u w) - 2*t*cos (proj K v u w)) wiener :=
    i.sub j
  change (∫ w, contrast t (proj K v u w) ∂wiener) = 0
  unfold contrast
  simp_rw [c]
  rw [integral_div,integral_add d (integrable_const _),integral_sub i j,integral_const_mul,
    a,b,integral_const,probReal_univ,one_smul]
  ring


def instrument (θ c : ℝ) (v : R3) : ℝ × R3 →ᵇ ℝ :=
  bounded (fun t => contrast (shrink θ c t.1) (scalar v t.2))
    (by have h := shrink_cont θ c; unfold contrast scalar; fun_prop)
    (fun _ => contrast_norm (damp_range _) _)

theorem top_meas (θ K : ℝ) :
    Measurable (fun z : Sticks × Noise =>
      (θ * pd z.1 0,bridge K (pd z.1) z.2 0 1)) :=
  (measurable_const.mul ((measurable_pd_eval 0).comp measurable_fst)).prodMk
    (Measurable.of_eval fun d => scalar_measurable K 0 1 d)

theorem Top.match_test (g : Top s K) (h : 0 ≤ K) (p : 0 < theta 3 s) (v : R3) :
    Match s K v := by
  let f := instrument (theta 3 s) (strength K v) v
  let a (z : Sticks × Noise) := f (theta 3 s * pd z.1 0,bridge K (pd z.1) z.2 0 1)
  have e : Integrable a target :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp
      (top_meas (theta 3 s) K)).aestronglyMeasurable (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have y : (∫ z, a z ∂target) = 0 := by
    rw [target,integral_prod _ e,← integral_zero Sticks ℝ]
    exact integral_congr_ae (pd_mass.mono fun _ m => contrast_zero h p m v)
  unfold Match
  rw [← y]
  exact g f

theorem phaseLoss_limit (p : 0 < theta 3 s) (h : Ranked s) (u : admissible m R)
    (B : BatchSmall (fun q => budgetAvg s R (logRank q))) (g : EmpiricalLaw s R)
    (e : Match s K v) :
    ∀ᶠ q : ℕ in atTop, Tendsto (fun n =>
      avg s n (R n) (phaseLoss (I := Fin (logRank q n)) (theta 3 s) (strength K v) v))
      atTop (𝓝 0) := by
  filter_upwards [visible_loss p h u B g (strength K v) v] with q t
  unfold Match at e
  simpa only [sub_sub_cancel,sub_zero] using e.sub t


end Detect

end PD3
