module

public import PD3.Wiener
public import PD3.TargetLaw

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open ProbabilityTheory
open scoped NNReal

instance target_probability : IsProbabilityMeasure target := by unfold target; infer_instance

theorem at_eq {a : ℝ} (ha : 0 ≤ a) : (fun w : Noise => w a) = brown a.toNNReal := by
  ext w
  simp [brown, Real.coe_toNNReal _ ha]

theorem eval_mem {a : ℝ} (ha : 0 ≤ a) : MemLp (fun w : Noise => w a) 2 wiener := by
  rw [at_eq ha]
  exact (brown_pre.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

theorem eval_mean {a : ℝ} (ha : 0 ≤ a) : (∫ w, w a ∂wiener) = 0 := by
  rw [at_eq ha]
  exact brown_pre.integral_eval _

theorem eval_cov {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    covariance (fun w => w a) (fun w => w b) wiener = min a b := by
  rw [at_eq ha,at_eq hb,brown_pre.covariance_eval]
  simp [Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hb,NNReal.coe_min]

theorem incr_mem {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : MemLp (incr a x) 2 wiener :=
  (eval_mem (add_nonneg ha hx)).sub (eval_mem ha)

theorem incr_mean {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : (∫ w, incr a x w ∂wiener) = 0 := by
  unfold incr
  rw [integral_sub ((eval_mem (add_nonneg ha hx)).integrable one_le_two)
    ((eval_mem ha).integrable one_le_two),eval_mean ha,eval_mean (add_nonneg ha hx),sub_zero]

theorem incr_cov {a b x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    covariance (incr a x) (incr b y) wiener =
      min (a+x) (b+y) - min (a+x) b - min a (b+y) + min a b := by
  unfold incr
  rw [covariance_fun_sub_fun_sub (eval_mem (add_nonneg ha hx)) (eval_mem ha)
    (eval_mem (add_nonneg hb hy)) (eval_mem hb),
    eval_cov (add_nonneg ha hx) (add_nonneg hb hy),eval_cov (add_nonneg ha hx) hb,
    eval_cov ha (add_nonneg hb hy),eval_cov ha hb]

theorem incr_disjoint {a b x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : a+x ≤ b) :
    covariance (incr a x) (incr b y) wiener = 0 := by
  rw [incr_cov ha hx (by linarith) hy,
    min_eq_left (by linarith : a+x ≤ b+y),min_eq_left h,
    min_eq_left (by linarith : a ≤ b+y), min_eq_left (by linarith : a ≤ b)]
  ring

theorem incr_nested {a b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h₁ : b ≤ a) (h₂ : a+x ≤ b+y) :
    covariance (incr a x) (incr b y) wiener = x := by
  rw [incr_cov (by linarith) hx hb (by linarith),min_eq_left h₂,
    min_eq_right (by linarith : b ≤ a+x),min_eq_left (by linarith : a ≤ b+y),min_eq_right h₁]
  ring

theorem incr_equal_start {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    covariance (incr a x) (incr a y) wiener = min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact incr_nested ha hx le_rfl (by linarith)
  rw [min_eq_right h,covariance_comm]
  exact incr_nested ha hy le_rfl (by linarith)

/-- The linear image of four evaluations, without any independence assumption. -/
theorem gaussian_increment_contrast {I : Type*} (K : ℝ) (a b x : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i) :
    IsGaussianProcess (fun i w => Real.sqrt K *
      (incr (a i) (x i) w - x i * incr (b i) 1 w)) wiener := by
  apply brown_pre.isGaussianProcess.of_isGaussianProcess
  intro i
  let A := (a i + x i).toNNReal
  let B := (a i).toNNReal
  let C := (b i + 1).toNNReal
  let D := (b i).toNNReal
  let T : Finset ℝ≥0 := {A,B,C,D}
  let a' : T := ⟨A,by simp [T]⟩
  let b' : T := ⟨B,by simp [T]⟩
  let c' : T := ⟨C,by simp [T]⟩
  let d' : T := ⟨D,by simp [T]⟩
  refine ⟨T, { toFun := fun z => Real.sqrt K * ((z a' - z b') - x i * (z c' - z d'))
               map_add' := by intros; simp; ring
               map_smul' := by intros; simp; ring },?_⟩
  intro w
  simp [a',b',c',d',A,B,C,D,brown,incr,Finset.restrict_def,
    Real.coe_toNNReal _ (ha i),Real.coe_toNNReal _ (hb i),
    Real.coe_toNNReal _ (add_nonneg (ha i) (hx i)),
    Real.coe_toNNReal _ (add_nonneg (hb i) zero_le_one)]

end PD3
