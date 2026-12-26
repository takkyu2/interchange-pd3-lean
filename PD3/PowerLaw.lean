module

public import PD3.ManyMarks
public import PD3.PhysicalBias

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}

variable {s : ℝ} {R : ℕ → ℕ}

theorem deviation {Y : Type} [Fintype Y] (ν : Law Y) (f : Y → ℝ) :
    ν.E (fun y => |f y|) ≤ Real.sqrt (ν.E (fun y => (f y)^2)) := by
  let b := ν.E (fun y => |f y|)
  have e : 0 ≤ ν.E (fun y => (f y)^2 - 2*b*|f y|+b^2) := by
    apply Law.nonneg_E
    intro y
    nlinarith [sq_abs (f y),sq_nonneg (|f y|-b)]
  rw [Law.add,Law.sub,Law.const_mul,Law.const] at e
  refine Real.le_sqrt_of_sq_le ?_
  change b^2 ≤ _
  change 0 ≤ ν.E _ - 2*b*b + b^2 at e
  linarith only [e]

theorem power_lip {a b : ℝ} (x : a ∈ Set.Icc (0:ℝ) 1) (y : b ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    |a^k-b^k| ≤ k * |a-b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a^(k+1)-b^(k+1) = (a^k-b^k)*a+b^k*(a-b) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg x.1,abs_of_nonneg (pow_nonneg y.1 _),
      Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) x.2).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ y.1 y.2))

theorem power_limit (hs : 0 < s) (v : Tendsto R atTop atTop)
    (a : Tendsto (fun n => torusTail 3 s (R n) n) atTop (𝓝 (theta 3 s))) (k : ℕ) :
    Tendsto (fun n => (spatialLaw s n).E (fun π => Pulse.population π (R n) ^ k))
      atTop (𝓝 (theta 3 s ^ k)) := by
  have h := (sample_mass hs v a).sqrt.const_mul (k:ℝ)
  rw [Real.sqrt_zero,mul_zero] at h
  rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  let μ := spatialLaw s n
  let F (π : State n) := Pulse.population π (R n)
  have t : theta 3 s ∈ Set.Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have c (π : State n) : F π ∈ Set.Icc (0:ℝ) 1 := (uniform (Point 3 n)).prob_mem _
  have f := deviation μ (fun π => F π-theta 3 s)
  have w : μ.E (fun π => (F π-theta 3 s)^2) =
      ∫ ω, (longFraction n (box s n ω) (R n)-theta 3 s)^2 ∂law 3 s := by
    simp only [μ,F,spatial_E,Pulse.population_eq]
  rw [w] at f
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg k))
  change |μ.E (fun π => F π ^ k) - theta 3 s^k| ≤ _
  rw [← μ.const (theta 3 s^k),← μ.sub,← μ.const_mul,abs_le]
  constructor
  · rw [← μ.neg]
    exact μ.mono fun π => (abs_le.mp (power_lip (c π) t k)).1
  exact μ.mono fun π => (abs_le.mp (power_lip (c π) t k)).2

end Marks

end PD3
