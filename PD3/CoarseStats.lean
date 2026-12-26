module

public import PD3.CoarseFine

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

variable {D J : Finset I} {M t z m K θ : ℝ} {f : I → ℝ}

theorem adjusted_mean (e : B ⊆ S) (a : Thin S M f) (h : width B ≤ M) (g : width D ≤ M) :
    ((shuffle S).E (adjusted S B D f) - Z S f)^2 ≤
      111438 * ((1+Z S f^2)/width B) := by
  have u := (Gap.Probe.mean_sq _ _).trans (adjust_integrated e a h g)
  rw [Law.sub] at u
  have v := (current_mean e f).trans (mul_le_mul_of_nonneg_left (a.base h).1 (by norm_num))
  have w := sq_split ((shuffle S).E (adjusted S B D f) - (shuffle S).E (current S B f))
    ((shuffle S).E (current S B f) - Z S f)
  rw [sub_add_sub_cancel] at w
  linarith only [u,v,w]

theorem adjusted_sq (e : B ⊆ S) (a : Thin S M f) (h : width B ≤ M) (g : width D ≤ M) :
    (shuffle S).E (fun σ => adjusted S B D f σ ^ 2) ≤ 159904 * (1+Z S f^2) := by
  have u := (adjust_integrated e a h g).trans
    (mul_le_mul_of_nonneg_left (div_le_self (by positivity) (width_one B)) (by norm_num))
  have v := (current_sq e f).trans (mul_le_mul_of_nonneg_left (a.base h).2 (by norm_num))
  have l (σ : Perm I) : adjusted S B D f σ ^ 2 ≤
      2*((adjusted S B D f σ-current S B f σ)^2+current S B f σ ^2) := by
    simpa only [sub_add_cancel] using
      sq_split (adjusted S B D f σ-current S B f σ) (current S B f σ)
  refine (Law.mono _ l).trans ?_
  rw [Law.const_mul,Law.add]
  linarith only [u,v]

def Fits (B : Finset I) (m θ t : ℝ) :=
  |θ*m/width B-1| ≤ t ∧ 1/width B ≤ t^2

def normalized (S B D : Finset I) (m θ : ℝ) (f : I → ℝ) (σ : Perm I) :=
  θ*m/width B * adjusted S B D f σ

omit [Fintype I] [DecidableEq I] in
theorem Fits.square (d : Fits B m θ t) (l : t ≤ 1) : (θ*m/width B)^2 ≤ 4 := by
  have r := abs_le.mp (d.1.trans l)
  nlinarith

theorem normalized_square (e : B ⊆ S) (a : Thin S M f) (h : width B ≤ M)
    (g : width D ≤ M) (d : Fits B m θ t) (l : t ≤ 1) :
    (shuffle S).E (fun σ => normalized S B D m θ f σ ^ 2) ≤ 640000 * (1+Z S f^2) := by
  simp only [normalized,mul_pow,Law.const_mul]
  refine (mul_le_mul (d.square l) (adjusted_sq e a h g)
    (Law.nonneg_E _ fun _ => sq_nonneg _) (by norm_num)).trans ?_
  linarith only [sq_nonneg (Z S f)]

omit [Fintype I] [DecidableEq I] in
theorem scaled_fraction {x : ℝ} (d : Fits B m θ t) (u : 0 ≤ x) :
    x/width B ≤ t^2*x := by
  exact (show x/width B = 1/width B*x by ring).le.trans (mul_le_mul_of_nonneg_right d.2 u)

theorem normalized_mean (e : B ⊆ S) (a : Thin S M f) (h : width B ≤ M)
    (g : width D ≤ M) (d : Fits B m θ t) (l : t ≤ 1) :
    ((shuffle S).E (normalized S B D m θ f) - Z S f)^2 ≤
      900000 * (t^2*(1+Z S f^2)) := by
  have u := (adjusted_mean e a h g).trans (mul_le_mul_of_nonneg_left
    (scaled_fraction d (by positivity)) (by norm_num))
  have v := mul_le_mul (d.square l) u (sq_nonneg _) (by norm_num)
  have r := pow_le_pow_left₀ (abs_nonneg _) d.1 2
  rw [sq_abs] at r
  have s := mul_le_mul r (le_add_of_nonneg_left (a := Z S f^2) zero_le_one)
    (sq_nonneg _) (sq_nonneg _)
  let c := θ*m/width B
  let w := (shuffle S).E (adjusted S B D f)
  change ((shuffle S).E (fun σ => c * adjusted S B D f σ) - _)^2 ≤ _
  rw [Law.const_mul]
  rw [show c * w - Z S f = c*(w-Z S f)+(c-1)*Z S f from by ring]
  refine (sq_split ..).trans ?_
  rw [mul_pow,mul_pow]
  change c^2*(w-Z S f)^2 ≤ _ at v
  change (c-1)^2*Z S f^2 ≤ _ at s
  linarith only [v,s,show 0 ≤ t^2*(1+Z S f^2) by positivity]

theorem normalized_energy (e : B ⊆ S) (a : Thin S M f) (h : width B ≤ M)
    (g : width D ≤ M) (d : Fits B m θ t) :
    (shuffle S).E (fun σ => (joined S B D f σ - Z S f)^2) ≤
      80146 * (t^2*(1+Z S f^2)) :=
  (joined_distance e a h g).trans (mul_le_mul_of_nonneg_left
    (scaled_fraction d (by positivity)) (by norm_num))

end Coarse
end Marks

end PD3
