module

public import PD3.JointCut

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open scoped ENNReal NNReal BoundedContinuousFunction
namespace Together
open ArcRoot
variable {s K θ : ℝ} {k n m : ℕ}

def both (s : ℝ) (a : Fin k → Point 3 n) (ω : Ω) : Record k :=
  (sampleAt s n k ω a,Phi s n ω)

theorem both_meas (s : ℝ) (a : Fin k → Point 3 n) :
    Measurable (both s a) := (sample_meas s a).prodMk (measurable_Phi s n)

theorem normalized (s : ℝ) (n k : ℕ) : test s n k (fun _ => 1) = 1 := by
  simp [test,evaluate,Law.const]

def recordLaw (s : ℝ) (n k : ℕ) : Measure (Record k) :=
  ∑ a : Fin k → Point 3 n, ((law 3 s).withDensity
    (fun ω => ENNReal.ofReal ((roots s n k ω).mass a))).map (fun ω => both s a ω)

theorem both_int (s : ℝ) (a : Fin k → Point 3 n) {f : Record k → ℝ}
    (h : Measurable f) {M : ℝ} (m : ∀ x, |f x| ≤ M) :
    Integrable (fun ω => (roots s n k ω).mass a * f (both s a ω)) (law 3 s) := by
  refine Integrable.of_bound ((root_meas s a).mul (h.comp
    (both_meas s a))).aestronglyMeasurable M (ae_of_all _ fun ω => ?_)
  have b : (roots s n k ω).mass a ≤ 1 :=
    (single_le_sum (f := (roots s n k ω).mass)
      (fun _ _ => (roots s n k ω).nonneg _) (mem_univ a)).trans_eq (roots s n k ω).norm
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((roots s n k ω).nonneg a)]
  exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (m _)

theorem recordLaw_eq (s : ℝ) (n : ℕ) {f : Record k → ℝ}
    (h : Measurable f) {M : ℝ} (m : ∀ x, |f x| ≤ M) :
    (∫ o, f o ∂recordLaw s n k) = test s n k f := by
  have v (a : Fin k → Point 3 n) : ∀ᵐ ω ∂law 3 s,
      ENNReal.ofReal ((roots s n k ω).mass a) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have b (a : Fin k → Point 3 n) : Integrable f
      (((law 3 s).withDensity (fun ω => ENNReal.ofReal ((roots s n k ω).mass a))).map
        (fun ω => both s a ω)) := by
    rw [integrable_map_measure h.aestronglyMeasurable (both_meas s a).aemeasurable,
      integrable_withDensity_iff (root_meas s a).ennreal_ofReal (v a)]
    simp only [ENNReal.toReal_ofReal ((roots _ _ _ _).nonneg _),comp_apply,
      mul_comm (f _)]
    exact both_int s a h m
  rw [recordLaw,integral_finsetSum_measure (fun a _ => b a)]
  unfold test evaluate Law.E
  change _ = ∫ ω, ∑ a, (roots s n k ω).mass a * f (both s a ω) ∂law 3 s
  rw [integral_finsetSum _ (fun a _ => both_int s a h m)]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_map (both_meas s a).aemeasurable h.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (root_meas s a).ennreal_ofReal (v a)]
  simp only [ENNReal.toReal_ofReal ((roots _ _ _ _).nonneg _),smul_eq_mul]

instance recordLaw_prob (s : ℝ) (n k : ℕ) : IsProbabilityMeasure (recordLaw s n k) := by
  have e := recordLaw_eq (k := k) s n (f := fun _ => 1) measurable_const
    (M := 1) (by simp)
  rw [integral_const,smul_eq_mul,mul_one,normalized] at e
  exact isProbabilityMeasure_iff_real.mpr e

theorem recordLaw_bcf (s : ℝ) (n : ℕ) (f : Record k →ᵇ ℝ) :
    (∫ o, f o ∂recordLaw s n k) = test s n k f :=
  recordLaw_eq s n f.continuous.measurable (M := ‖f‖) fun x =>
    (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x)

end Together

end PD3
