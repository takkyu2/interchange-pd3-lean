module

public import PD3.ExpDetect
public import PD3.PermCF

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real
variable {x y z c a δ ε : ℝ}


open Stein
variable {θ : ℝ}

def proportion (θ x : ℝ) := min 1 (max (x/θ) 0)

def spread (θ x : ℝ) := proportion θ x * (1-proportion θ x)

def shrink (θ c x : ℝ) := damp (spread θ x * c)

theorem proportion_bounds (θ x : ℝ) : proportion θ x ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_right ..),min_le_left ..⟩

theorem proportion_lip (h : 0 < θ) (x y : ℝ) :
    |proportion θ x - proportion θ y| ≤ |x-y| / θ := by
  unfold proportion
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]; positivity
  refine (abs_max_sub_max_le_abs ..).trans_eq ?_
  rw [← sub_div,abs_div,abs_of_pos h]

theorem spread_bounds (θ x : ℝ) : spread θ x ∈ Set.Icc 0 1 := by
  obtain ⟨u,v⟩ := proportion_bounds θ x
  exact ⟨mul_nonneg u (sub_nonneg.mpr v),
    (mul_le_of_le_one_right u (sub_le_self _ u)).trans v⟩

theorem spread_pair (b : x ∈ Set.Icc (0:ℝ) 1) (d : y ∈ Set.Icc (0:ℝ) 1) :
    |x*(1-x)-y*(1-y)| ≤ |x-y| := by
  rw [show x*(1-x)-y*(1-y) = (x-y)*(1-x-y) by ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [b.2,d.2],by linarith [b.1,d.1]⟩)

theorem spread_lip (h : 0 < θ) (x y : ℝ) :
    |spread θ x - spread θ y| ≤ |x-y|/θ :=
  (spread_pair (proportion_bounds θ x) (proportion_bounds θ y)).trans (proportion_lip h x y)

theorem shrink_lip (h : 0 < θ) (c x y : ℝ) :
    |shrink θ c x - shrink θ c y| ≤ (|c| / θ) * |x-y| := by
  refine (damp_lip ..).trans ?_
  rw [← sub_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right (spread_lip h x y) (abs_nonneg _)).trans_eq (by ring)

theorem shrink_cont (θ : ℝ) (c : ℝ) : Continuous (shrink θ c) := by
  unfold shrink spread proportion damp
  fun_prop

theorem spread_scale (h : 0 < θ) (u : x ∈ Set.Icc (0:ℝ) 1) :
    spread θ (θ*x) = x*(1-x) := by
  simp only [spread,proportion,mul_div_cancel_left₀ _ h.ne',max_eq_left u.1,min_eq_right u.2]

theorem pd_positive : ∀ᵐ u ∂sticks, 0 < pd u 0 * (1-pd u 0) := by
  filter_upwards [Separation.strict_law] with u a
  have b := ((pd_summable u).sum_le_tsum (range 2) (fun i _ => pd_nonneg u i)).trans (pd_le u)
  rw [sum_range_succ,sum_range_one] at b
  exact mul_pos (a.1 _) (by linarith only [b,a.1 1])


open scoped BoundedContinuousFunction

def shadow (θ : ℝ) (j : ℕ) : (Fin 1 → ℝ) →ᵇ ℝ :=
  let F : C((Fin 1 → ℝ), ℝ) := ⟨fun x => blind j (spread θ (x 0)), by
    unfold blind spread proportion; fun_prop⟩
  BoundedContinuousFunction.mkOfBound F 1 (fun x y => by
    have hx : F x ∈ Set.Icc 0 1 := blind_bounds j (spread_bounds ..).1
    have hy : F y ∈ Set.Icc 0 1 := blind_bounds j (spread_bounds ..).1
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hx.1,hy.2],by linarith [hy.1,hx.2]⟩)

theorem shadow_limit (t : 0 < θ) :
    Tendsto (fun j => ∫ u, shadow θ j (fun i => θ * pd u i.val) ∂sticks)
      atTop (𝓝 0) := by
  rw [← integral_zero Sticks ℝ]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_
    (integrable_const _) ?_ ?_
  · intro j
    exact ((shadow θ j).continuous.measurable.comp (Measurable.of_eval fun i : Fin 1 =>
      (measurable_const (a := θ)).mul (measurable_pd_eval i.val))).aestronglyMeasurable
  · intro j
    refine ae_of_all _ fun u => ?_
    change ‖blind j (spread θ (θ*pd u 0))‖ ≤ (1:ℝ)
    have a := blind_bounds j (spread_bounds θ (θ*pd u 0)).1
    rw [Real.norm_eq_abs,abs_of_nonneg a.1]; exact a.2
  refine pd_positive.mono fun u v => ?_
  change Tendsto (fun j => blind j (spread θ (θ*pd u 0))) atTop (𝓝 0)
  rw [spread_scale t ⟨pd_nonneg ..,pd_unit ..⟩]
  exact blind_limit v

theorem shadow_small {s : ℝ} (t : 0 < theta 3 s) (r : Ranked s) (h : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ n in atTop,
      (∫ ω, blind j (spread (theta 3 s) (share s n ω 0)) ∂law 3 s) < ε := by
  obtain ⟨j,b⟩ := ((shadow_limit t).eventually (gt_mem_nhds h)).exists
  exact ⟨j,(r 1 (shadow (theta 3 s) j)).eventually (gt_mem_nhds b)⟩


end Detect

end PD3
