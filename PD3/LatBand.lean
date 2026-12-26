module

public import PD3.BandScale

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open Gap Gap.Wind
set_option synthInstance.maxSize 512
variable {s z : ℝ} {n t a b m M j k : ℕ}

def continued (s : ℝ) (b : ℕ) := {ω : Ω | Long (lattice s ω) 0 b}

def latBefore (s : ℝ) (b t : ℕ) :=
  ∫ ω in continued s b, latX s t 0 ω ^ 2 ∂law 3 s

theorem continued_meas (s : ℝ) (b : ℕ) : MeasurableSet (continued s b) :=
  measurable_long (measurable_lattice s) 0 b

theorem latBefore_inf (hs : 0 < s) (b t : ℕ) : rawSecond s t ≤ latBefore s b t :=
  setIntegral_mono_set (latX_int hs t 2 0).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ h i _ => h i)

theorem latBefore_limit (hs : 0 < s) (t : ℕ) :
    Tendsto (fun b => latBefore s (b-1) t) atTop (𝓝 (rawSecond s t)) := by
  unfold latBefore
  change Tendsto _ _ (𝓝 (∫ ω in infiniteOrigin s, latX s t 0 ω ^ 2 ∂law 3 s))
  simp_rw [← integral_indicator (continued_meas ..),← integral_indicator (infiniteOrigin_meas ..)]
  refine tendsto_integral_of_dominated_convergence (fun ω => latX s t 0 ω ^ 2) (fun b =>
    ((latX_int hs t 2 0).indicator (continued_meas s (b-1))).aestronglyMeasurable)
    (latX_int hs t 2 0) ?_ (ae_of_all _ fun ω => ?_)
  · intro b
    refine ae_of_all _ fun ω => ?_
    by_cases h : ω ∈ continued s (b-1)
    · rw [Set.indicator_of_mem h,Real.norm_of_nonneg (sq_nonneg _)]
    rw [Set.indicator_of_notMem h,norm_zero]
    exact sq_nonneg _
  refine tendsto_const_nhds.congr' ?_
  by_cases h : InfiniteAt (lattice s ω) 0
  · refine Eventually.of_forall fun b => ?_
    dsimp only
    rw [Set.indicator_of_mem (show ω ∈ infiniteOrigin s from h),
      Set.indicator_of_mem (show ω ∈ continued s (b-1) from fun i _ => h i)]
  have q := h
  unfold InfiniteAt at q
  push Not at q
  obtain ⟨i,e⟩ := q
  filter_upwards [eventually_ge_atTop (i+2)] with b l
  rw [Set.indicator_of_notMem (show ω ∉ infiniteOrigin s from h),
    Set.indicator_of_notMem (show ω ∉ continued s (b-1) from fun t => t i (by omega) e)]

theorem band_error {U W : Set Ω} (ω : Ω) {x y d v : ℝ} (hv : 0 < v)
    (a : v ≤ 2*d) :
    |U.indicator (fun _ => x^2) ω - W.indicator (fun _ => y^2) ω| ≤
      (x^4 + y^4 + 2*d^2) / v := by
  rw [le_div_iff₀ hv]
  have h : |U.indicator (fun _ => x^2) ω - W.indicator (fun _ => y^2) ω| ≤ x^2+y^2 := by
    simp only [Set.indicator,abs_le]
    split_ifs <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
  refine (mul_le_mul h a hv.le (by positivity)).trans ?_
  nlinarith only [sq_nonneg (x^2-d),sq_nonneg (y^2-d)]

theorem path_cost (s : ℝ) (ω : Ω) (h : 0 < n) (i : t ≤ M) (j : b ≤ M) :
    |(continued s b).indicator (fun ω => latX s t 0 ω ^ 2) ω -
      (surviving s n b).indicator (fun ω => boxX s n t 0 ω ^ 2) ω| ≤
    (latX s t 0 ω ^ 4 + boxX s n t 0 ω ^ 4 + 2 * (travel s n M ω:ℝ)^2) / n := by
  by_cases u : 2 * travel s n M ω ≤ n
  · have l := (confined ((Nat.mul_le_mul_left 2 (travel_mono s n ω i)).trans u)).2
    have y : ω ∈ surviving s n b ↔ ω ∈ continued s b :=
      coupled_long ((Nat.mul_le_mul_left 2 (travel_mono s n ω j)).trans u)
    simp only [Set.indicator,y,boxX,latX,l,sub_self,abs_zero]
    positivity
  have a : (n:ℝ) ≤ 2*(travel s n M ω:ℝ) := by exact_mod_cast Nat.le_of_not_ge u
  simpa only [Set.indicator] using band_error (U := continued s b) (W := surviving s n b) ω
    (x := latX s t 0 ω) (y := boxX s n t 0 ω) (Nat.cast_pos.mpr h) a

theorem torus_fourth (hs : 0 < s) (n t : ℕ) :
    (∫ ω, boxX s n t 0 ω ^ 4 ∂law 3 s) ≤ (t:ℝ)^4 * (24*jumpExp s) := by
  have a := travel_moments hs n t 4 (by decide)
  refine (integral_mono (boxX_int hs n t 4 0) a.1 ?_).trans (by
    simpa [Nat.factorial] using a.2)
  intro ω
  change boxX s n t 0 ω ^ 4 ≤ _
  rw [← (abs_of_nonneg (by positivity : (0:ℝ) ≤ boxX s n t 0 ω ^ 4)),abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((coord_radius ..).trans
    (Nat.cast_le.mpr (radius_S s n t ω))) _



theorem lat_torus_compare (hs : 0 < s) (h : 0 < n) (i : t ≤ M) (j : b ≤ M) :
    |latBefore s b t - before s n b t| ≤
      ((t:ℝ)^4 * (48*jumpExp s) + (M:ℝ)^2 * (4*jumpExp s)) / n := by
  have a := (latX_int hs t 2 0).indicator (continued_meas s b)
  have u := (boxX_int hs n t 2 0).indicator (surviving_meas s n b)
  have l := latX_int hs t 4 0
  have y := boxX_int hs n t 4 0
  obtain ⟨w,e⟩ := travel_moments hs n M 2 (by decide)
  rw [latBefore,before,← integral_indicator (continued_meas s b),
    ← integral_indicator (surviving_meas s n b),← integral_sub a u]
  refine abs_integral_le_integral_abs.trans ((integral_mono (a.sub u).abs
    (((l.add y).add (w.const_mul 2)).div_const n) (fun ω => path_cost s ω h i j)).trans ?_)
  erw [integral_div,integral_add' (l.add y) (w.const_mul 2),integral_add' l y,
    integral_const_mul]
  norm_num [Nat.factorial] at e
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [lat_fourth hs t,torus_fourth hs n t,e]



end Pin

end PD3
