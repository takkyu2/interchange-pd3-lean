module

public import PD3.PinAxisMoment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Current MeshLift
namespace Pin
open Marks Gap Gap.Wind VectorOrder ProbabilityTheory
set_option synthInstance.maxSize 512
variable {s K p H : ℝ} {n m r j : ℕ} {d e : Fin 3} {P : Finset (Point 3 n)} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {x : I → Point 3 n} {R : ℕ → ℕ}

def clipErr (H t : ℝ) := min 1 |t-H|

theorem clip_range (H t : ℝ) : 0 ≤ clipErr H t ∧ clipErr H t ≤ 1 :=
  ⟨le_min zero_le_one (abs_nonneg _),min_le_left ..⟩

theorem clip_lip (H t u : ℝ) : |clipErr H t - clipErr H u| ≤ |t-u| := by
  unfold clipErr
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simp [abs_nonneg]) ?_)
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (t-H) (u-H)

def skewProbe (s : ℝ) (n : ℕ) (d e : Fin 3) (H : ℝ) (P : Finset (Point 3 n)) :=
  ∫ ω, clipErr H (skew s n P d e ω) ∂law 3 s

theorem skewClip_int (s : ℝ) (P : Finset (Point 3 n)) (d e : Fin 3) (H : ℝ) :
    Integrable (fun ω => clipErr H (skew s n P d e ω)) (law 3 s) := by
  refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun ω => ?_)
  · exact ((show Measurable (clipErr H) by unfold clipErr; fun_prop).comp
      (skew_meas s P d e)).aestronglyMeasurable
  rw [Real.norm_eq_abs,abs_of_nonneg (clip_range ..).1]
  exact (clip_range ..).2

theorem skewProbe_range (s : ℝ) (P : Finset (Point 3 n)) (d e : Fin 3) (H : ℝ) :
    0 ≤ skewProbe s n d e H P ∧ skewProbe s n d e H P ≤ 1 := by
  refine ⟨integral_nonneg fun _ => (clip_range ..).1,?_⟩
  simpa [skewProbe] using integral_mono (skewClip_int s P d e H)
    (integrable_const 1) (fun ω => (clip_range ..).2)

theorem skewProbe_delete (hs : 0 < s) (P : Finset (Point 3 n)) (d e : Fin 3) (H : ℝ) :
    ∑ x ∈ P, |skewProbe s n d e H (P.erase x) - skewProbe s n d e H P| ≤
      4 * ∫ ω, skew s n P d e ω ∂law 3 s := by
  let f (x) (ω) := |clipErr H (skew s n (P.erase x) d e ω)-clipErr H (skew s n P d e ω)|
  have j (x) : Integrable (f x) (law 3 s) :=
    ((skewClip_int ..).sub (skewClip_int ..)).abs
  have u (x) (_ : x ∈ P) :
      |skewProbe s n d e H (P.erase x)-skewProbe s n d e H P| ≤ ∫ ω, f x ω ∂law 3 s := by
    rw [skewProbe,skewProbe,← integral_sub (skewClip_int ..) (skewClip_int ..)]
    exact abs_integral_le_integral_abs
  refine (sum_le_sum u).trans ?_
  rw [← integral_finsetSum P (fun x _ => j x),← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun x _ => j x))
    ((skew_int hs ..).const_mul _) fun ω => ?_
  exact (sum_le_sum (fun x (_ : x ∈ P) => clip_lip H (skew s n (P.erase x) d e ω)
    (skew s n P d e ω))).trans (erase_sum _ _ P)


def skewBern (s p : ℝ) (n : ℕ) (d e : Fin 3) (H : ℝ) :=
  (chooseSet (Point 3 n) p).E (skewProbe s n d e H)

def skewBatch (s : ℝ) (n m : ℕ) (d e : Fin 3) (H : ℝ) :=
  (batch (Fin m) (Point 3 n)).E fun x => skewProbe s n d e H (pins x)

theorem skew_batch :
    ∀ᶠ s : ℝ in atTop, ∀ (d e : Fin 3) (H : ℝ), BatchSmall (fun q n =>
      skewBern s (pinRate q n) n d e H - skewBatch s n (logRank q n) d e H) := by
  filter_upwards [costPower_uniform,eventually_gt_atTop 0] with s b hs
  intro d e H
  obtain ⟨k,u⟩ := b 0
  refine (compare_small.mul ((slow_const 2).mul ((slow_const 1).add
    ((slow_const 16).mul ((slow_const (eraseRate 0)).mul (slow_log.pow k)))))).mono
      (Eventually.of_forall fun q => ?_)
  filter_upwards [u,logRank_pos q,rate_mem q] with n l p w
  have h := (div_le_one (V_pos n)).mp w.2
  rw [skewBern,skewBatch,pinRate,← vol_eq n]
  rw [← vol_eq n] at h
  have z := (l.2 ∅).1.trans (l.2 ∅).2
  refine compare_pins p h (fun P => ?_) (fun P => ⟨(skewProbe_range ..).1,?_⟩)
  · have a := (l.2 (P.image (Axis.site d n))).2
    have c := (l.2 (P.image (Axis.site e n))).2
    refine (skewProbe_delete hs P d e H).trans ?_
    linarith only [skew_mean_le hs P d e,a,c]
  exact (skewProbe_range ..).2.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) z))


end Pin

end PD3
