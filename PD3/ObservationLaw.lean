module

public import PD3.PathShuffle
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open scoped ENNReal BoundedContinuousFunction
variable {s K θ : ℝ} {k n : ℕ}

def observation (s : ℝ) (n k : ℕ) : Measure (Observation k) :=
  ∑ a : Fin k → Point 3 n, ((law 3 s).withDensity
    (fun ω => ENNReal.ofReal ((roots s n k ω).mass a))).map (fun ω => sampleAt s n k ω a)

theorem root_meas (s : ℝ) (a : Fin k → Point 3 n) :
    Measurable (fun ω => (roots s n k ω).mass a) :=
  measurable_obs s n (fun cs _ _ => (joint fun i : Fin k => pick n (entry cs i.val)).mass a)

theorem sample_meas (s : ℝ) (a : Fin k → Point 3 n) :
    Measurable (fun ω => sampleAt s n k ω a) :=
  Measurable.of_eval fun i => (share_meas s n i.val).prodMk (path_meas s n i.val (a i).val)

theorem fixed_int (s : ℝ) (a : Fin k → Point 3 n) {f : Observation k → ℝ}
    (h : Measurable f) {M : ℝ} (m : ∀ x, |f x| ≤ M) :
    Integrable (fun ω => (roots s n k ω).mass a * f (sampleAt s n k ω a)) (law 3 s) := by
  refine Integrable.of_bound ((root_meas s a).mul (h.comp
    (sample_meas s a))).aestronglyMeasurable M (ae_of_all _ fun ω => ?_)
  have b : (roots s n k ω).mass a ≤ 1 :=
    (single_le_sum (f := (roots s n k ω).mass)
      (fun _ _ => (roots s n k ω).nonneg _) (mem_univ a)).trans_eq (roots s n k ω).norm
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((roots s n k ω).nonneg a)]
  exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (m _)

theorem observation_eq (s : ℝ) (n : ℕ) {f : Observation k → ℝ}
    (h : Measurable f) {M : ℝ} (m : ∀ x, |f x| ≤ M) :
    (∫ o, f o ∂observation s n k) = testAt s n k f := by
  have v (a : Fin k → Point 3 n) : ∀ᵐ ω ∂law 3 s,
      ENNReal.ofReal ((roots s n k ω).mass a) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have b (a : Fin k → Point 3 n) : Integrable f
      (((law 3 s).withDensity (fun ω => ENNReal.ofReal ((roots s n k ω).mass a))).map
        (fun ω => sampleAt s n k ω a)) := by
    rw [integrable_map_measure h.aestronglyMeasurable (sample_meas s a).aemeasurable,
      integrable_withDensity_iff (root_meas s a).ennreal_ofReal (v a)]
    simp only [ENNReal.toReal_ofReal ((roots _ _ _ _).nonneg _),comp_apply,
      mul_comm (f _)]
    exact fixed_int s a h m
  rw [observation,integral_finsetSum_measure (fun a _ => b a)]
  unfold testAt conditional Law.E
  rw [integral_finsetSum _ (fun a _ => fixed_int s a h m)]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_map (sample_meas s a).aemeasurable h.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (root_meas s a).ennreal_ofReal (v a)]
  simp only [ENNReal.toReal_ofReal ((roots _ _ _ _).nonneg _),smul_eq_mul]

instance observation_prob (s : ℝ) (n k : ℕ) : IsProbabilityMeasure (observation s n k) := by
  have e := observation_eq (k := k) s n (f := fun _ => 1) measurable_const
    (M := 1) (by simp)
  rw [integral_const,smul_eq_mul,mul_one,testAt_normalized] at e
  exact isProbabilityMeasure_iff_real.mpr e

theorem observation_bcf (s : ℝ) (n : ℕ) (f : Observation k →ᵇ ℝ) :
    (∫ o, f o ∂observation s n k) = testAt s n k f :=
  observation_eq s n f.continuous.measurable (M := ‖f‖) fun x =>
    (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x)

end ArcRoot

end PD3
