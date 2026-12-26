module

public import PD3.JointCut
public import PD3.Reduction

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open scoped ENNReal NNReal BoundedContinuousFunction
namespace Together
open ArcRoot
variable {s K θ : ℝ} {k n m : ℕ}

theorem eval_meas {Y : Ω → ℝ} (u : Measurable Y) (s : ℝ) (n : ℕ) {g : Record k → ℝ}
    (h : Measurable g) : Measurable (evaluate s n k Y g) := by
  unfold evaluate Law.E
  exact Finset.measurable_fun_sum _ fun a _ =>
    (root_meas s a).mul (h.comp ((sample_meas s a).prodMk u))

theorem eval_int {Y : Ω → ℝ} (u : Measurable Y) (s : ℝ) (n : ℕ) (g : Record k →ᵇ ℝ) :
    Integrable (evaluate s n k Y g) (law 3 s) := by
  refine Integrable.of_bound (eval_meas u s n g.continuous.measurable).aestronglyMeasurable
    ‖g‖ (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨((roots s n k ω).const (-‖g‖)).symm.le.trans
    (Law.mono _ fun r => (abs_le.mp (g.norm_coe_le_norm _)).1),
    (Law.mono _ fun r => (abs_le.mp (g.norm_coe_le_norm _)).2).trans_eq (Law.const _ _)⟩

theorem target_cut (θ : ℝ) (hK : 0 ≤ K) (g : Record k →ᵇ ℝ) :
    Tendsto (fun m => ∫ z, g (limiting θ K k z, cutInf K m z) ∂target) atTop
      (𝓝 (∫ z, g (limit θ K k z) ∂target)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun m =>
    (g.continuous.measurable.comp ((limiting_measurable θ K k).prodMk
      (cutInf_meas K m))).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _) ?_
  exact (cutInf_tendsto hK).mono fun z hz => (g.continuous.tendsto _).comp
    (tendsto_const_nhds.prodMk_nhds hz)

variable {L : ℝ≥0} {g : Record k →ᵇ ℝ}

theorem local_bound (h : LipschitzWith L g) (s : ℝ) (n m : ℕ) (ω : Ω) :
    |evaluate s n k (Phi s n) g ω - evaluate s n k (cutEnergy s n m) g ω| ≤
      L * (Phi s n ω - cutEnergy s n m ω) := by
  let μ := roots s n k ω
  let b := (L:ℝ) * (Phi s n ω - cutEnergy s n m ω)
  let f (r : Fin k → Point 3 n) :=
    g (sampleAt s n k ω r, Phi s n ω) - g (sampleAt s n k ω r, cutEnergy s n m ω)
  have a (r : Fin k → Point 3 n) : |f r| ≤ b := by
    have u := h.dist_le_mul (sampleAt s n k ω r, Phi s n ω)
      (sampleAt s n k ω r, cutEnergy s n m ω)
    rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (cutEnergy_le ..))] at u
    exact u
  unfold evaluate
  rw [← Law.sub,abs_le]
  exact ⟨(μ.const (-b)).symm.le.trans (μ.mono fun r => (abs_le.mp (a r)).1),
    (μ.mono fun r => (abs_le.mp (a r)).2).trans_eq (μ.const b)⟩

theorem integrated (h : LipschitzWith L g) (hs : 0 < s) (n m : ℕ) :
    dist (test s n k g) (∫ ω, evaluate s n k (cutEnergy s n m) g ω ∂law 3 s) ≤
      L * ∫ ω, Phi s n ω - cutEnergy s n m ω ∂law 3 s := by
  rw [test,Real.dist_eq,← integral_sub (eval_int (measurable_Phi s n) s n g)
    (eval_int (cutEnergy_meas s n m) s n g),← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun ω => abs_nonneg _) ((cut_error_int hs n m).const_mul _)
    (ae_of_all _ fun ω => local_bound h s n m ω))

theorem lip_limit (a : Joint s K) (p : WindingLimit s K) (hs : 0 < s) (hK : 0 ≤ K)
    (h : LipschitzWith L g) : Tendsto (fun n => test s n k g) atTop
      (𝓝 (∫ z, g (limit (theta 3 s) K k z) ∂target)) := by
  refine approx_limit (target_cut (theta 3 s) hK g) (fun m => truncated a m g) ?_
  intro ε he
  filter_upwards [a.rankedEnds.cut_error hs hK (p.upper hs)
    (by positivity : 0 < ε/((L:ℝ)+1))] with m hm
  filter_upwards [hm] with n hn
  refine (integrated h hs n m).trans_lt ?_
  have x := (lt_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp hn
  have b : (0:ℝ) ≤ ∫ ω, Phi s n ω - cutEnergy s n m ω ∂law 3 s :=
    integral_nonneg fun ω => sub_nonneg.mpr (cutEnergy_le ..)
  linarith only [x,b]

end Together

end PD3
