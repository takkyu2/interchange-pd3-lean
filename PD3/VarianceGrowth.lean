module

public import PD3.LatticeMGF

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real

theorem root_norm {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (h : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (√(∫ x, f x ^ 2 ∂μ)) := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),sqrt_eq_rpow]
  simp [norm_eq_abs,one_div]

theorem root_variation {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |√(∫ x, f x ^ 2 ∂μ) - √(∫ x, g x ^ 2 ∂μ)| ≤ √(∫ x, (f x - g x)^2 ∂μ) := by
  have a := eLpNorm_add_le (f := f-g) (g := g) (μ := μ) (p := 2) (by norm_num)
  have b := eLpNorm_sub_le (f := f) (g := f-g) (μ := μ) (p := 2) (by norm_num)
  rw [sub_add_cancel,root_norm hf,root_norm (hf.sub hg),root_norm hg,
    ← ENNReal.ofReal_add (sqrt_nonneg _) (sqrt_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at a
  rw [sub_sub_cancel,root_norm hg,root_norm (hf.sub hg),root_norm hf,
    ← ENNReal.ofReal_add (sqrt_nonneg _) (sqrt_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at b
  simp only [Pi.sub_apply] at a b
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

variable {s : ℝ}

theorem raw_nonneg (s : ℝ) (k : ℕ) : 0 ≤ rawSecond s k := by
  exact integral_nonneg fun _ => sq_nonneg _

theorem raw_zero (s : ℝ) : rawSecond s 0 = 0 := by
  simp [rawSecond,latticeDisplacement]

theorem raw_variation (hs : 0 < s) (j k : ℕ) :
    |√(rawSecond s (j+k)) - √(rawSecond s j)| ≤ √(rawSecond s k) := by
  have a (r) : MemLp (latticeDisplacement s r) 2 ((law 3 s).restrict (infiniteOrigin s)) :=
    (memLp_two_iff_integrable_sq (physical_integrability hs r).1.aestronglyMeasurable).mpr
      (physical_integrability hs r).2
  have b := root_variation (a (j+k)) (a j)
  rw [raw_increment hs j k] at b
  exact b

theorem raw_ballistic (hs : 0 < s) (k : ℕ) : rawSecond s k ≤ k^2 * (2*s) := by
  have a (j) : √(rawSecond s j) ≤ j * √(2*s) := by
    induction j with
    | zero => simp [raw_zero]
    | succ j ih =>
      have h := (abs_le.mp (raw_variation hs j 1)).2
      push_cast
      linarith [sqrt_le_sqrt (raw_one_le hs)]
  have h := pow_le_pow_left₀ (sqrt_nonneg _) (a k) 2
  rwa [sq_sqrt (raw_nonneg ..),mul_pow,sq_sqrt (by positivity : 0 ≤ 2*s)] at h

end PD3
