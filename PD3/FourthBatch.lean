module

public import PD3.FourthControl

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s C A H B : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}
  {W : Finset I → ℕ → ℝ}

theorem sample_cauchy {X : Type} [Fintype X] (μ : Law X) (x y z : X → ℝ)
    (a : ∀ i, 0 ≤ x i) (b : ∀ i, 0 ≤ y i) (h : ∀ i, z i ^ 2 ≤ x i * y i) :
    (μ.E z)^2 ≤ μ.E x * μ.E y := by
  unfold Law.E
  refine Probe.weighted_cauchy _ _ _ _ (fun i => mul_nonneg (μ.nonneg i) (a i))
    (fun i => mul_nonneg (μ.nonneg i) (b i)) ?_
  intro i _
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)).trans_eq (by ring)

theorem rejoined_nn (S : Finset I) (y : I → ℝ) :
    0 ≤ rejoined S y 4 :=
  Law.nonneg_E _ fun _ => by positivity

theorem zz_bound (S : Finset I) (y : I → ℝ) :
    Z S y ^ 2 ≤ 4 * rejoined S y 2 :=
  (pow_le_pow_left₀ (Z_nn ..) (le_add_of_nonneg_right (sq_nonneg (T S y))) 2).trans
    (size_second S y)

def zzAt (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) :=
  incoming s n r (I := I) (fun S y => Z S y ^ 2)

def zzMean (s : ℝ) (n r m : ℕ) := ∫ ω, zzAt (Fin m) s n r ω ∂law 3 s

variable (I) in
theorem zz_int (hs : 0 < s) (n r : ℕ) :
    Integrable (zzAt I s n r) (law 3 s) := by
  have a := mixPower_int hs (W := fun (_ : Finset I) _ => 1) (by intros; simp) n r 2
  refine (a.const_mul 4).mono' (incoming_meas _ _ _ _).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have u : 0 ≤ zzAt I s n r ω := Law.nonneg_E _ (fun _ => sq_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg u,mixPower,incoming,← Law.const_mul]
  exact Law.mono _ fun x => zz_bound _ _

variable (I) in
theorem err_batch (s : ℝ) (n r : ℕ) (ω : Ω) :
    (24*mixPower s n r (I := I) (fun _ _ => 1) 2 ω - 13*zzAt I s n r ω)^2 ≤
      (324 * (1 + 16 * mixPower s n r (I := I) (fun _ _ => 1) 4 ω)) *
      (totalAt I s n r ω + highAt I s n r ω) := by
  let μ := batch I (Point 3 n)
  let S (x : I → Point 3 n) := liveSet s n ω r x
  let y := entries (I := I) s n ω
  have a := sample_cauchy μ (fun x => 324*(1+16*rejoined (S x) (y x) 4))
    (fun x => T (S x) (y x)^2+highEntry (y x)) (fun x => err4 (S x) (y x))
    (fun _ => mul_nonneg (by norm_num) (add_nonneg zero_le_one
      (mul_nonneg (by norm_num) (rejoined_nn ..))))
    (fun _ => add_nonneg (sq_nonneg _) (highEntry_nn _)) (fun _ => err4_square ..)
  simp only [err4,Law.const_mul,Law.sub,Law.add,Law.const] at a
  exact a


theorem err_mean (hs : 0 < s) (n r m : ℕ) :
    (24*mixMean s n r m 2 - 13*zzMean s n r m)^2 ≤
      (324 * (1 + 16 * mixMean s n r m 4)) *
      (markTotal s n r m + highMean s n r m) := by
  let W : Finset (Fin m) → ℕ → ℝ := fun _ _ => 1
  have h : ∀ S k, |W S k| ≤ 1 := by simp [W]
  have a := mixPower_int hs h n r 2
  have b := zz_int (Fin m) hs n r
  have c := mixPower_int hs h n r 4
  have d := totalAt_int (Fin m) hs n r
  have e := high_int (Fin m) hs n r
  have f := ((integrable_const (1:ℝ)).add (c.const_mul 16)).const_mul 324
  have g := (a.const_mul 24).sub (b.const_mul 13)
  have t := TailEstimate.integrated f (d.add e) g
    (fun _ => mul_nonneg (by norm_num) (add_nonneg zero_le_one
      (mul_nonneg (by norm_num) (Law.nonneg_E _ (fun _ => rejoined_nn ..)))))
    (fun _ => add_nonneg (Law.nonneg_E _ fun _ => sq_nonneg _) (high_range ..).1)
    (err_batch (Fin m) s n r)
  simp only [Pi.add_apply,Pi.sub_apply,integral_sub (a.const_mul _) (b.const_mul _),
    integral_add (integrable_const _) (c.const_mul 16),integral_add d e,integral_const_mul,
    integral_const,probReal_univ,one_smul] at t
  exact t

end Marks

end PD3
