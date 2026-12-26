module

public import PD3.RankLog
public import PD3.HighScatter

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Gap.Wind
namespace TailEstimate
variable {s : ℝ} {n : ℕ} {X Y : Ω → ℝ}

private theorem cs_scalar {M A B : ℝ} (a : 0 ≤ A) (b : 0 ≤ B)
    (h : ∀ u v : ℝ, 2*u*v*M ≤ u^2*A+v^2*B) :
    M^2 ≤ A*B := by
  rcases a.eq_or_lt with rfl|z
  · have t := h (1+B) M
    rw [zero_mul]
    linarith only [t,mul_nonneg (sq_nonneg M) b]
  apply le_of_mul_le_mul_left _ z
  linarith only [h M A]

theorem integrated {Z : Ω → ℝ}
    (i : Integrable X (law 3 s)) (j : Integrable Y (law 3 s)) (k : Integrable Z (law 3 s))
    (a : ∀ ω, 0 ≤ X ω) (b : ∀ ω, 0 ≤ Y ω) (z : ∀ ω, Z ω ^ 2 ≤ X ω * Y ω) :
    (∫ ω, Z ω ∂law 3 s)^2 ≤ (∫ ω, X ω ∂law 3 s) * (∫ ω, Y ω ∂law 3 s) := by
  refine cs_scalar (integral_nonneg a) (integral_nonneg b) fun u v => ?_
  have c (ω) : (2*u*v)*Z ω ≤ u^2*X ω + v^2*Y ω := by
    have x := a ω
    have y := b ω
    have q := mul_le_mul_of_nonneg_left (z ω) (sq_nonneg (u*v))
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [q,sq_nonneg (u^2*X ω - v^2*Y ω)]
  have e := integral_mono (k.const_mul (2*u*v)) ((i.const_mul (u^2)).add (j.const_mul (v^2))) c
  simp only [Pi.add_apply] at e
  rwa [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at e

theorem by_winding (hs : 0 < s) (e : ℕ)
    (i : Integrable X (law 3 s)) (k : Integrable Y (law 3 s))
    (a : ∀ ω, 0 ≤ X ω) (u : ∀ ω, X ω ≤ Phi s n ω)
    (b : ∀ ω, 0 ≤ Y ω) (h : ∀ ω, Y ω ≤ X ω * Phi s n ω ^ e) :
    (∫ ω, Y ω ∂law 3 s)^2 ≤ (∫ ω, X ω ∂law 3 s) *
      (∫ ω, Phi s n ω ^ (2*e+1) ∂law 3 s) := by
  refine integrated i (Phi_moments hs n _) k a (fun _ => pow_nonneg (Phi_nonneg ..) _) ?_
  intro ω
  refine (pow_le_pow_left₀ (b ω) (h ω) 2).trans ?_
  rw [mul_pow,pow_succ (Phi s n ω) (2*e),mul_comm 2 e,pow_mul,← mul_assoc,mul_right_comm (X ω) _ (Phi s n ω)]
  exact mul_le_mul_of_nonneg_right
    (by rw [_root_.sq]; exact mul_le_mul_of_nonneg_left (u ω) (a ω)) (sq_nonneg _)

end TailEstimate

open Gap.Wind
namespace TailEstimate
variable {s : ℝ} {n : ℕ} {X Y : Ω → ℝ}

theorem by_short (hs : 0 < s) (M e : ℕ)
    (k : Integrable Y (law 3 s))
    (b : ∀ ω, 0 ≤ Y ω) (h : ∀ ω, Y ω ≤ shortEnergy s n M ω * Phi s n ω ^ e) :
    (∫ ω, Y ω ∂law 3 s)^2 ≤ (∫ ω, shortEnergy s n M ω ∂law 3 s) *
      (∫ ω, Phi s n ω ^ (2*e+1) ∂law 3 s) :=
  by_winding hs e (short_int hs n M) k (short_nn s n M)
    (fun ω => part_le_Phi s n ω (fun C => C.card ≤ M)) b h

theorem high_le {a b c : ℝ} (p : 0 ≤ a) (u : a ≤ b) (v : b ≤ c) (e : ℕ) :
    a^(e+1) ≤ b*c^e := by
  rw [pow_succ']
  exact mul_le_mul u (pow_le_pow_left₀ p (u.trans v) e) (pow_nonneg p e) (p.trans u)

theorem product_int (hs : 0 < s) (i : Integrable X (law 3 s))
    (v : ∀ ω, 0 ≤ X ω) (u : ∀ ω, X ω ≤ Phi s n ω) (e : ℕ) :
    Integrable (fun ω => X ω * Phi s n ω ^ e) (law 3 s) := by
  refine (Phi_moments hs n (e+1)).mono'
    (i.aestronglyMeasurable.mul ((measurable_Phi s n).pow_const e).aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (v ω) (pow_nonneg (Phi_nonneg ..) _)),pow_succ']
  exact mul_le_mul_of_nonneg_right (u ω) (pow_nonneg (Phi_nonneg ..) _)

end TailEstimate

end PD3
