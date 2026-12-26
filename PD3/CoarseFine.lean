module

public import PD3.CoarseCurrent

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {D J : Finset I} {M t : ℝ} {f : I → ℝ}

def strain (S : Finset I) (f : I → ℝ) := T S f^2 + highEntry f

def Thin (S : Finset I) (M : ℝ) (f : I → ℝ) := M^6 * strain S f ≤ 1

omit [DecidableEq I] in
theorem strain_nn (S : Finset I) (f : I → ℝ) : 0 ≤ strain S f :=
  add_nonneg (sq_nonneg _) (highEntry_nn _)

omit [DecidableEq I] in
theorem Thin.little (a : Thin S M f) (h : width B ≤ M) {r : ℝ} (u : 0 ≤ r)
    (v : r ≤ strain S f) (k : ℕ) (w : k ≤ 5) : M^k * r ≤ 1 / width B := by
  have p := (width_one B).trans h
  have e := width_pos B
  rw [le_div_iff₀ e,mul_right_comm]
  refine le_trans (mul_le_mul ?_ v u (by positivity)) a
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    ((pow_succ M k).symm.le.trans (pow_le_pow_right₀ p (by omega)))

omit [DecidableEq I] in
theorem Thin.spare (a : Thin S M f) (h : width B ≤ M) :
    width B^4 * debris S f ≤ 1 / width B := by
  have e := width_pos B
  have l := strain_nn S f
  have u := a.little h l le_rfl 0 (by decide)
  rw [pow_zero,one_mul] at u
  have v := u.trans (div_le_self zero_le_one (width_one _))
  refine (mul_le_mul (pow_le_pow_left₀ e.le h 4) ?_ (debris_nn _ _)
    (by positivity)).trans (a.little h l le_rfl 4 (by decide))
  have b : debris S f ≤ strain S f ^ 2 := by
    unfold strain debris
    linarith only [mul_nonneg (sq_nonneg (T S f)) (highEntry_nn f)]
  exact b.trans (by nlinarith)

omit [DecidableEq I] in
theorem Thin.extras (a : Thin S M f) (h : width B ≤ M) (g : width D ≤ M) :
    width B^2*T D f^2 ≤ 1 / width B ∧ Z D f ≤ 1 / width B := by
  have p := (width_one B).trans h
  have e := width_pos B
  have u := highEntry_nn f
  have v := Z_nn D f
  have y := (active_peak D f).trans (mul_le_mul_of_nonneg_right g u)
  have r := le_add_of_nonneg_left (sq_nonneg (T S f)) (a := highEntry f)
  constructor
  · have l := (cauchy D f).trans (mul_le_mul g y v (by positivity))
    refine (mul_le_mul (pow_le_pow_left₀ e.le h 2) l (sq_nonneg _) (by positivity)).trans ?_
    convert a.little h u r 4 (by decide) using 1
    ring
  simpa only [pow_one] using y.trans (by simpa only [pow_one] using a.little h u r 1 (by decide))

omit [DecidableEq I] in
theorem Thin.base (a : Thin S M f) (h : width B ≤ M) :
    allowance S B f ≤ (1+Z S f^2) / width B ∧ budget S B f ≤ 1+Z S f^2 := by
  constructor
  · rw [allowance,add_div,add_comm]
    exact add_le_add (a.spare h) le_rfl
  rw [budget,add_comm]
  exact add_le_add ((a.spare h).trans (div_le_self zero_le_one (width_one _))) le_rfl

def adjusted (S B D : Finset I) (f : I → ℝ) (σ : Perm I) :=
  width B * (T B (collect S B f σ)+T D f)^2

def joined (S B D : Finset I) (f : I → ℝ) (σ : Perm I) :=
  energy S B f σ + Z D f

theorem shifted {x y b : ℝ} (h : 1 ≤ b) :
    |b*(x+y)^2-b*x^2| ≤ b*x^2/b + 2*(b^2*y^2) := by
  have u : 0 < b := by linarith
  rw [mul_div_cancel_left₀ _ u.ne',abs_le]
  constructor <;> linarith only [sq_nonneg (x-b*y),sq_nonneg (x+b*y),
    mul_le_mul_of_nonneg_right (show b ≤ b^2 by nlinarith) (sq_nonneg y),
    mul_nonneg u.le (sq_nonneg y)]

theorem adjust_distance (a : Thin S M f) (h : width B ≤ M) (g : width D ≤ M)
    (σ : Perm I) :
    (adjusted S B D f σ - current S B f σ)^2 ≤
      (2*current S B f σ ^ 2 + 8)/width B := by
  have d : |adjusted S B D f σ - current S B f σ| ≤
      current S B f σ /width B + 2*(1/width B) :=
    (shifted (width_one B)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.extras h g).1 (by norm_num)))
  rw [← mul_div_assoc,← add_div] at d
  have k := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs,div_pow] at k
  have w := width_pos B
  exact k.trans (div_le_div₀
    (by positivity) (by linarith only [sq_nonneg (current S B f σ-2)]) w (by nlinarith [width_one B]))

theorem sq_split (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  linarith only [sq_nonneg (x-y)]

theorem adjust_integrated (e : B ⊆ S) (a : Thin S M f) (h : width B ≤ M) (g : width D ≤ M) :
    (shuffle S).E (fun σ => (adjusted S B D f σ - current S B f σ)^2) ≤
      53304 * ((1+Z S f^2)/width B) := by
  refine (Law.mono _ (adjust_distance a h g)).trans ?_
  simp only [div_eq_mul_inv,Law.mul_const,Law.add,Law.const_mul,Law.const]
  rw [← mul_assoc]
  have w := width_pos B
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have q := (current_sq e f).trans (mul_le_mul_of_nonneg_left (a.base h).2 (by norm_num))
  linarith only [q,sq_nonneg (Z S f)]

theorem joined_distance (e : B ⊆ S) (a : Thin S M f) (h : width B ≤ M) (g : width D ≤ M) :
    (shuffle S).E (fun σ => (joined S B D f σ - Z S f)^2) ≤
      80146 * ((1+Z S f^2)/width B) := by
  have d (σ : Perm I) : (joined S B D f σ - Z S f)^2 ≤
      2*((Z B (collect S B f σ) - Z S f)^2 + Z D f^2) := by
    rw [joined,energy,add_sub_right_comm]
    exact sq_split ..
  refine (Law.mono _ d).trans ?_
  rw [Law.const_mul,Law.add,Law.const]
  have u := (distance_cost e f).trans (mul_le_mul_of_nonneg_left (a.base h).1 (by norm_num))
  have w := width_pos B
  have r := (a.extras h g).2
  have v : Z D f^2 ≤ (1+Z S f^2)/width B := by
    refine (pow_le_pow_left₀ (Z_nn ..) r 2).trans ?_
    rw [div_pow,one_pow]
    exact div_le_div₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _)) w
      (by nlinarith [width_one B])
  linarith only [u,v]

end Coarse
end Marks

end PD3
