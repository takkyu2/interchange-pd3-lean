module

public import PD3.StickStrict
public import PD3.RankedLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Separation
open scoped BoundedContinuousFunction
variable {k i n j : ℕ} {s θ η ε : ℝ} {ω : Ω}

def penalty (k j : ℕ) (x : Fin (k+1) → ℝ) :=
  ∑ i : Fin k, min 1 (max 0 (2 - ((j:ℝ)+1) * (x i.castSucc - x i.succ)))

theorem penalty_bounds (k j : ℕ) (x : Fin (k+1) → ℝ) :
    penalty k j x ∈ Set.Icc 0 (k:ℝ) := by
  refine ⟨sum_nonneg fun _ _ => le_min zero_le_one (le_max_left ..),?_⟩
  exact (sum_le_sum fun _ _ => min_le_left (1:ℝ) _).trans_eq (by simp)

def score (k j : ℕ) : (Fin (k+1) → ℝ) →ᵇ ℝ :=
  let F : C((Fin (k+1) → ℝ), ℝ) := ⟨penalty k j,by unfold penalty; fun_prop⟩
  BoundedContinuousFunction.mkOfBound F k fun x y => by
    rw [Real.dist_eq,abs_le]
    change -(k:ℝ) ≤ penalty k j x - penalty k j y ∧ _
    have a := penalty_bounds k j x
    have b := penalty_bounds k j y
    exact ⟨by linarith [a.1,b.2],by
      change penalty k j x - penalty k j y ≤ (k:ℝ)
      linarith [a.2,b.1]⟩

def spaced (k : ℕ) (η : ℝ) (f : ℕ → ℝ) :=
  ∀ i < k, f (i+1) + 2*η < f i

theorem gap_lower (j : ℕ) {f : ℕ → ℝ}
    (h : ¬spaced k (1/(2*((j:ℝ)+1))) f) :
    1 ≤ penalty k j (fun i => f i.val) := by
  unfold spaced at h
  push Not at h
  obtain ⟨i,m,q⟩ := h
  let a : Fin k := ⟨i,m⟩
  unfold penalty
  refine le_trans ?_ (single_le_sum (fun _ _ => le_min zero_le_one (le_max_left ..))
    (mem_univ a))
  apply le_min le_rfl
  apply le_max_of_le_right
  change 1 ≤ 2 - ((j:ℝ)+1) * (f i - f (i+1))
  have g : f i - f (i+1) ≤ 1/((j:ℝ)+1) := by
    have y : 2 * (1/(2*((j:ℝ)+1))) = 1/((j:ℝ)+1) := by field_simp
    linarith
  linarith only [(le_div_iff₀ (by positivity : 0 < (j:ℝ)+1)).mp g]

theorem gap_zero (hθ : 0 < θ) (k : ℕ) {u : Sticks} (h : StrictAnti (pd u)) :
    Tendsto (fun j => penalty k j (fun i => θ * pd u i.val)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have a : ∀ᶠ j : ℕ in atTop, ∀ i : Fin k, 2 ≤ ((j:ℝ)+1) *
      (θ * pd u i.castSucc.val - θ * pd u i.succ.val) := by
    refine eventually_all.mpr fun i => ?_
    have d : 0 < θ * pd u i.castSucc.val - θ * pd u i.succ.val :=
      sub_pos.mpr (mul_lt_mul_of_pos_left (h (Nat.lt_succ_self i.val)) hθ)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2 / (θ * pd u i.castSucc.val - θ * pd u i.succ.val)))] with j g
    exact (div_le_iff₀ d).mp (g.trans (le_add_of_nonneg_right zero_le_one))
  filter_upwards [a] with j p
  symm
  exact sum_eq_zero fun i _ => by
    rw [max_eq_left (sub_nonpos.mpr (p i)),min_eq_right zero_le_one]


theorem gap_limit (hθ : 0 < θ) (k : ℕ) :
    Tendsto (fun j => ∫ u, score k j (fun i => θ * pd u i.val) ∂sticks)
      atTop (𝓝 0) := by
  rw [← integral_zero Sticks ℝ]
  refine tendsto_integral_of_dominated_convergence (fun _ => (k:ℝ)) ?_
    (integrable_const _) ?_ ?_
  · intro j
    exact ((score k j).continuous.measurable.comp (Measurable.of_eval fun i : Fin (k+1) =>
      (measurable_const (a := θ)).mul ((measurable_pi_apply i.val).comp pd_measurable))).aestronglyMeasurable
  · intro j
    refine ae_of_all _ fun u => ?_
    have b := penalty_bounds k j (fun i => θ * pd u i.val)
    change ‖penalty k j (fun i => θ * pd u i.val)‖ ≤ (k:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg b.1]
    exact b.2
  exact strict_law.mono fun _ h => gap_zero hθ k h.2

def crowd (s : ℝ) (k : ℕ) (η : ℝ) (n : ℕ) (ω : Ω) :=
  ind (¬spaced k η (share s n ω))

theorem crowd_int (s : ℝ) (k : ℕ) (η : ℝ) (n : ℕ) :
    Integrable (crowd s k η n) (law 3 s) := by
  have a : Measurable (crowd s k η n) := measurable_obs s n fun cs _ _ =>
    ind (¬spaced k η (fun i => ((entry cs i).card:ℝ)/V n))
  exact unit_integrable a fun _ => ind_mem _

theorem rank_separation (a : Ranked s) (b : 0 < theta 3 s) (k : ℕ) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, (∫ ω, crowd s k η n ω ∂law 3 s) < ε := by
  obtain ⟨j,h⟩ := ((gap_limit b k).eventually (gt_mem_nhds e)).exists
  let η := 1/(2*((j:ℝ)+1))
  refine ⟨η,by unfold η; positivity,?_⟩
  filter_upwards [(a _ (score k j)).eventually (gt_mem_nhds h)] with n z
  have u : Measurable (fun ω => score k j fun i => share s n ω i.val) :=
    (score k j).continuous.measurable.comp (Measurable.of_eval fun i : Fin (k+1) => share_meas s n i.val)
  have w : Integrable (fun ω => score k j fun i => share s n ω i.val) (law 3 s) := by
    refine (integrable_const (k:ℝ)).mono' u.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have v := penalty_bounds k j (fun i => share s n ω i.val)
    change ‖penalty k j (fun i => share s n ω i.val)‖ ≤ (k:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg v.1]
    exact v.2
  refine lt_of_le_of_lt (integral_mono (crowd_int s k η n) w ?_) z
  intro ω
  by_cases g : ¬spaced k η (share s n ω)
  · rw [crowd,ind_true g]
    exact gap_lower j g
  rw [crowd,ind_false g]
  exact (penalty_bounds k j (fun i => share s n ω i.val)).1


end Separation

end PD3
