module

public import PD3.PinSkewCompare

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

theorem clip_square {a b c : ℝ} (K : ℝ) (h : 0 ≤ c) (l : c ≤ 2*a + 2*b) :
    (c-2*K)^2 ≤ (1+12*K^2)*clipErr (2*K) c + 12*((a-K)^2+(b-K)^2) := by
  unfold clipErr
  rcases le_total |c-2*K| 1 with t|t
  · rw [min_eq_right t]
    have u : (c-2*K)^2 ≤ |c-2*K| := by
      rw [← sq_abs,pow_two]
      exact mul_le_of_le_one_right (abs_nonneg _) t
    exact u.trans (le_add_of_le_of_nonneg
      (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg K])) (by positivity))
  rw [min_eq_left t,mul_one]
  rcases le_total (2*K) c with y|y
  · have z := pow_le_pow_left₀ (sub_nonneg.mpr y) (sub_le_sub l (le_refl (2*K))) 2
    linarith only [z,sq_nonneg (a-b),sq_nonneg (a-2*K),sq_nonneg (b-2*K)]
  have z := pow_le_pow_left₀ (sub_nonneg.mpr y) (sub_le_self (2*K) h) 2
  linarith only [z,sq_nonneg K,sq_nonneg (a-K),sq_nonneg (b-K)]

theorem skew_loss (hs : 0 < s) (P : Finset (Point 3 n)) (d e : Fin 3) (K : ℝ) :
    Integrable (fun ω => (skew s n P d e ω-2*K)^2) (law 3 s) ∧
    (∫ ω, (skew s n P d e ω-2*K)^2 ∂law 3 s) ≤
      (1+12*K^2)*skewProbe s n d e (2*K) P +
      12*((∫ ω, (axial s n P d ω-K)^2 ∂law 3 s)+(∫ ω, (axial s n P e ω-K)^2 ∂law 3 s)) := by
  have a := (axial_loss hs P d K).1
  have b := (axial_loss hs P e K).1
  have c := (skewClip_int s P d e (2*K)).const_mul (1+12*K^2)
  have j : Integrable (fun ω => (axial s n P d ω-K)^2+(axial s n P e ω-K)^2)
      (law 3 s) := a.add b
  have g (ω : Ω) := clip_square K (skew_nn (s := s) (P := P) (d := d) (e := e) (ω := ω))
    skew_upper
  have l := c.add (j.const_mul 12)
  have i : Integrable (fun ω => (skew s n P d e ω-2*K)^2) (law 3 s) := by
    refine l.mono' (((skew_meas s P d e).sub measurable_const).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact g ω
  refine ⟨i,?_⟩
  rw [skewProbe,← integral_add a b,← integral_const_mul,← integral_const_mul,
    ← integral_add c (j.const_mul 12)]
  exact integral_mono i l g


def skewLoss (s p : ℝ) (n : ℕ) (d e : Fin 3) (H : ℝ) :=
  (chooseSet (Point 3 n) p).E fun P => ∫ ω, (skew s n P d e ω-H)^2 ∂law 3 s

theorem skew_clip_sq (hs : 0 < s) (P : Finset (Point 3 n)) (d e : Fin 3) (K : ℝ) :
    skewProbe s n d e (2*K) P ^ 2 ≤ ∫ ω, (skew s n P d e ω-2*K)^2 ∂law 3 s := by
  have u (x : ℝ) : clipErr (2*K) x ^ 2 ≤ (x-2*K)^2 * 1 := by
    rw [mul_one,← sq_abs (x-2*K)]
    exact pow_le_pow_left₀ (clip_range ..).1 (min_le_right ..) _
  have t := TailEstimate.integrated (skew_loss hs P d e K).1 (integrable_const (1:ℝ))
    (skewClip_int s P d e (2*K)) (fun _ => sq_nonneg _) (fun _ => zero_le_one)
    (fun _ => u _)
  simpa only [skewProbe,integral_const,probReal_univ,one_smul,mul_one] using t

theorem skew_sandwich (hs : 0 < s) (p : ℝ) (n : ℕ) (d e : Fin 3) (K : ℝ) :
    0 ≤ skewBern s p n d e (2*K) ∧
    skewBern s p n d e (2*K)^2 ≤ skewLoss s p n d e (2*K) ∧
    skewLoss s p n d e (2*K) ≤
      (1+12*K^2)*skewBern s p n d e (2*K) + 24*bernLoss s p n K := by
  let μ := chooseSet (Point 3 n) p
  have a := μ.mono (fun P => (skewProbe_range s (n := n) P d e (2*K)).1)
  rw [Law.const] at a
  refine ⟨a,(Probe.mean_sq μ (skewProbe s n d e (2*K))).trans
    (μ.mono fun P => skew_clip_sq hs P d e K),?_⟩
  have y := μ.mono fun P => (skew_loss hs P d e K).2
  simp only [μ,Law.add,Law.const_mul,axial_bern hs] at y
  refine y.trans_eq ?_
  unfold skewBern
  ring


end Pin

end PD3
