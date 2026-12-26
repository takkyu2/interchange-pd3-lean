module

public import PD3.PrefixEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

/-- Weighted energy, for a function of the length divided by the physical volume. -/
def tilt (s : ℝ) (n : ℕ) (f : ℝ → ℝ) (ω : Ω) :=
  ∑ C ∈ loops s n ω, energy s n ω C * f ((C.card:ℝ)/V n)

theorem tilt_rank (s : ℝ) (n : ℕ) (f : ℝ → ℝ) (ω : Ω) :
    tilt s n f ω = ∑ i ∈ range (loops s n ω).card, rankCost s n f ω i := by
  rw [tilt,← rank_sum (loops s n ω)
    (fun C => energy s n ω C * f ((C.card:ℝ)/V n))]
  simp only [rankCost,terminal_sq,share,lengthAt,cycleAt]

theorem prefix_le_tilt (s : ℝ) (n k : ℕ) {f : ℝ → ℝ} (hp : ∀ x, 0 ≤ f x) (ω : Ω) :
    prefixCost s n k f ω ≤ tilt s n f ω := by
  rw [tilt_rank]
  refine (min_le_left ..).trans ?_
  rcases le_total k (loops s n ω).card with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h)
      fun i _ _ => mul_nonneg (sq_nonneg _) (hp _)
  exact le_of_eq (sum_subset (f := rankCost s n f ω) (range_mono h) (fun i _ hi => by
    rw [rankCost,terminal_pad (not_lt.mp (mt mem_range.mpr hi))]
    simp)).symm

theorem tilt_bounds (s : ℝ) (n : ℕ) {f : ℝ → ℝ} (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (ω : Ω) : tilt s n f ω ∈ Set.Icc (0:ℝ) (Phi s n ω) :=
  ⟨sum_nonneg (fun _ _ => mul_nonneg (energy_nonneg ..) (hb _).1),
   sum_le_sum fun _ _ => mul_le_of_le_one_right (energy_nonneg ..) (hb _).2⟩

theorem tilt_int {s : ℝ} (hs : 0 < s) (n : ℕ) {f : ℝ → ℝ} (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable (tilt s n f) (law 3 s) := by
  have hm : Measurable (tilt s n f) :=
    measurable_obs s n fun cs _ g =>
      ∑ C ∈ cs, ((((∑ x ∈ C, g x) 0 : ℤ) : ℝ) ^ 2 / V n) * f ((C.card:ℝ)/V n)
  refine (Phi_integrable hs n).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (tilt_bounds s n hb ω).1]
  exact (tilt_bounds s n hb ω).2

theorem tilt_compl (s : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    tilt s n (fun x => 1-f x) = fun ω => Phi s n ω - tilt s n f ω := by
  ext
  simp [tilt,Phi,mul_sub,sum_sub_distrib]

def intensity (θ K : ℝ) (f : ℝ → ℝ) :=
  K * ∫ t : unitInterval, (1-(t:ℝ)) * f (θ*t)

theorem intensity_compl (θ K : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    intensity θ K (fun x => 1-f x) = K/2 - intensity θ K f := by
  have a : Integrable (fun t : unitInterval => 1-(t:ℝ)) volume :=
    unit_integrable (by fun_prop) fun t => bounded_one_sub t.property
  have b : Integrable (fun t : unitInterval => (1-(t:ℝ)) * f (θ*t)) volume :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have m : (∫ t : unitInterval, 1-(t:ℝ)) = 1/2 := by
    simpa [one_add_one_eq_two] using uniform_residual_pow 1
  unfold intensity
  simp_rw [mul_sub,mul_one]
  rw [integral_sub a b,m]
  ring

variable {s K : ℝ}

theorem RankedEnds.tilt_lower (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    {c : ℝ} (hc : c < intensity (theta 3 s) K f) :
    ∀ᶠ n : ℕ in atTop, c < (∫ ω, tilt s n f ω ∂law 3 s) := by
  have q := clipWeight_mean hK (scale_meas (theta 3 s) hf.measurable) (fun _ => hb _)
  obtain ⟨k,hk⟩ := (q.eventually (lt_mem_nhds hc)).exists
  filter_upwards [(h.prefix k hf (fun _ => (hb _).1) continuous_id').eventually
    (lt_mem_nhds hk)] with n hn
  exact lt_of_lt_of_le hn (integral_mono_of_nonneg
    (Eventually.of_forall fun ω => (clipSum_bounds (fun i =>
      show 0 ≤ rankCost s n f ω i from mul_nonneg (sq_nonneg _) (hb _).1) k).1)
    (tilt_int hs n hb) (Eventually.of_forall (prefix_le_tilt s n k (fun _ => (hb _).1))))

theorem RankedEnds.tilt_limit (h : RankedEnds s K) (hs : 0 < s) (hK : 0 ≤ K)
    (hu : MomentUpper s (K/2) 1) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ ω, tilt s n f ω ∂law 3 s) atTop
      (𝓝 (intensity (theta 3 s) K f)) := by
  refine tendsto_order.mpr ⟨fun _ hc => h.tilt_lower hs hK hf hb hc,?_⟩
  intro b hb'
  obtain ⟨d,hd,hd'⟩ := exists_between hb'
  have a := h.tilt_lower hs hK (f := fun x => 1-f x) (continuous_const.sub hf)
    (fun x => bounded_one_sub (hb x))
    (show K/2 - d < intensity (theta 3 s) K (fun x => 1-f x) by
      rw [intensity_compl _ _ hf]; linarith)
  filter_upwards [a,hu (K/2+(b-d)) (by linarith)] with n hn en
  rw [tilt_compl,integral_sub (Phi_integrable hs n) (tilt_int hs n hb)] at hn
  simp only [pow_one] at en
  linarith

end PD3
