module

public import PD3.GaussianMoment
public import PD3.PositiveSum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open ProbabilityTheory
open scoped NNReal

theorem raw_four (t u : ℝ≥0) :
    (∫ w, (w t - w u)^4 ∂gauss) = 3 * |(t:ℝ)-u|^2 := by
  simpa only [Pi.sub_apply, coe_nndist, Real.dist_eq] using! normal_four (coordinates.hasLaw_sub t u)

theorem raw_int (t u : ℝ≥0) : Integrable (fun w => (w t - w u)^4) gauss :=
  gauss_int_pow (coordinates.hasLaw_sub t u).hasGaussianLaw (by decide)

theorem mesh_real (n j : ℕ) : (meshTime n j : ℝ) = j / 2^n := by simp [meshTime]

theorem place_error (n : ℕ) (t : ℝ≥0) :
    |(meshTime n (place n t) : ℝ) - (t:ℝ)| ≤ (1/2:ℝ)^n := by
  rw [mesh_real,place,div_pow,one_pow,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr ((div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
      (Nat.floor_le (by positivity : 0 ≤ (t:ℝ) * 2^n))))]
  rw [sub_le_iff_le_add',← add_div,le_div_iff₀ (by positivity)]
  exact (Nat.lt_floor_add_one _).le

theorem stair_eval (t : ℝ≥0) :
    ∀ᵐ w ∂gauss, Tendsto (fun n => stair n w t) atTop (𝓝 (w t)) := by
  let F := fun (n : ℕ) (w : Raw) => (stair n w t - w t)^4
  have h : Summable fun n => ∫ w, F n w ∂gauss := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun w =>
      show 0 ≤ (stair n w t - w t)^4 by positivity)) ?_
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (1/2)^2)
        (by norm_num)).mul_left 3)
    intro n
    dsimp only [F,stair]
    rw [raw_four, pow_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (place_error n t) 2) (by norm_num)
  have b := (positive_sum (F := F) (fun n => raw_int ..)
    (fun n w => show 0 ≤ (stair n w t - w t)^4 by positivity) h).1
  filter_upwards [b] with w hw
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hw.tendsto_atTop_zero.eventually (gt_mem_nhds (pow_pos hε 4))] with n hn
  rw [Real.dist_eq]
  exact lt_of_pow_lt_pow_left₀ 4 hε.le (by rw [Even.pow_abs (by decide : Even 4)]; exact hn)

def ratio : ℝ := 9 / 10

theorem ratio_pos : 0 < ratio := by norm_num [ratio]
theorem ratio_lt : ratio < 1 := by norm_num [ratio]

def gridCost (m n : ℕ) (w : Raw) : ℝ :=
  (∑ j ∈ range (m*2^n), (w (meshTime n (j+1))-w (meshTime n j))^4) / (ratio^n)^4

theorem grid_int (m n : ℕ) : Integrable (gridCost m n) gauss :=
  (integrable_finsetSum (range (m*2^n)) (fun j _ => raw_int (meshTime n (j+1))
    (meshTime n j))).div_const _

theorem grid_mean (m n : ℕ) :
    (∫ w, gridCost m n w ∂gauss) = (m:ℝ)*3*(1/(2*ratio^4))^n := by
  have e (j) : (meshTime n (j+1):ℝ) - meshTime n j = 1/2^n := by
    rw [mesh_real,mesh_real,Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left]
  unfold gridCost
  rw [integral_div,integral_finsetSum _ (fun j _ => raw_int ..)]
  simp_rw [raw_four,e, sq_abs]
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    div_pow,one_pow,div_pow,one_pow,mul_pow,pow_right_comm ratio 4 n]
  have := ratio_pos
  field_simp

def GridRegular (w : Raw) : Prop := ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
  ∀ j < m*2^n, dist (w (meshTime n j)) (w (meshTime n (j+1))) ≤ ratio^n

theorem grid_regular : ∀ᵐ w ∂gauss, GridRegular w := by
  apply ae_all_iff.mpr
  intro m
  have h : Summable fun n => ∫ w, gridCost m n w ∂gauss := by
    simp_rw [grid_mean]
    exact (summable_geometric_of_lt_one (by norm_num [ratio]) (by norm_num [ratio])).mul_left _
  have b := (positive_sum (grid_int m) (fun n w => by unfold gridCost; positivity) h).1
  filter_upwards [b] with w hw
  filter_upwards [hw.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn j hj
  have hr := ratio_pos
  have u := (div_lt_iff₀ (by positivity : 0 < (ratio^n)^4)).mp hn
  rw [one_mul] at u
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [dist_comm,Real.dist_eq,Even.pow_abs (by decide : Even 4)]
  exact (single_le_sum (f := fun j => (w (meshTime n (j+1))-w (meshTime n j))^4)
    (fun _ _ => by positivity) (mem_range.mpr hj)).trans u.le

end PD3
