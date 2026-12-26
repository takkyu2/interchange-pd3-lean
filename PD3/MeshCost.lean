module

public import PD3.StoppedAbel

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open Gap Gap.Wind
set_option synthInstance.maxSize 512
variable {s z : ℝ} {n t a b m M j k : ℕ}

open Real Marks
variable {r C H : ℝ} {u v : ℕ → ℝ}

theorem square_mesh (h : r ∈ Set.Ioo 0 1) :
    HasSum (fun j : ℕ => ((j+1:ℕ):ℝ)^2 * r^j) ((1+r)/(1-r)^3) := by
  have p : ‖r‖ < 1 := by rw [Real.norm_of_nonneg h.1.le]; exact h.2
  have b := hasSum_sq_mul_geometric_of_norm_lt_one p
  have a := hasSum_coe_mul_geometric_of_norm_lt_one p
  have c := hasSum_geometric_of_lt_one h.1.le h.2
  have l := (b.add (a.mul_left 2)).add c
  have w : 0 < 1-r := sub_pos.mpr h.2
  convert l using 1
  · funext j
    push_cast; ring
  field_simp
  ring

theorem mesh_half (p : 1 < m) (j M : ℕ) (h : M ≤ j) :
    Abel.mesh m ^ j ≤ exp (-(M:ℝ)/(2*m)) * Abel.mesh (2*m)^j := by
  have y := (Abel.mesh_mem p).1
  have z := (Abel.mesh_mem (show 1 < 2*m by omega)).1
  have b : Abel.mesh m ≤ exp (-1/(2*m)) * Abel.mesh (2*m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) z.le)
    unfold Abel.mesh
    push_cast
    have q : 0 < (m:ℝ) := by positivity
    field_simp
    nlinarith
  refine (pow_le_pow_left₀ y.le b j).trans ?_
  rw [mul_pow,← exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg z.le _)
  apply exp_le_exp.mpr
  rw [← mul_div_assoc,mul_neg_one]
  exact div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr h)) (by positivity)

theorem mesh_mass (p : 1 < m) (H : ℝ) :
    HasSum (fun j : ℕ => H * Abel.mesh m ^ j) (H * m) := by
  have h := Abel.mesh_mem p
  have b := (hasSum_geometric_of_lt_one h.1.le h.2).mul_left H
  rwa [show 1-Abel.mesh m = 1/(m:ℝ) by simp [Abel.mesh],one_div,inv_inv] at b

theorem mesh_price (p : 1 < m) (H : ℝ) :
    HasSum (fun j : ℕ => H * (((j+1:ℕ):ℝ)^2 * Abel.mesh m ^ j))
      (H * ((1+Abel.mesh m)*m^3)) := by
  have b := (square_mesh (Abel.mesh_mem p)).mul_left H
  rw [show 1-Abel.mesh m = 1/(m:ℝ) by simp [Abel.mesh],one_div,inv_pow,div_inv_eq_mul] at b
  exact b

theorem mesh_transfer (p : 1 < m) (c : 0 ≤ C) (w : 0 ≤ H)
    (hu : ∀ t : ℕ, u t ∈ Set.Icc 0 ((t:ℝ)^2*C))
    (hv : ∀ t : ℕ, v t ∈ Set.Icc 0 ((t:ℝ)^2*C))
    (h : ∀ j, j < M → |u (j+1)-v (j+1)| ≤ H) :
    |Abel.geometric u m - Abel.geometric v m| ≤
      H/m + 16*C*m*exp (-(M:ℝ)/(2*m)) := by
  let E := exp (-(M:ℝ)/(2*m))
  have z : 0 < E := exp_pos _
  have q : 1 < 2*m := by omega
  have a := series_shift (fun t => (hu t).1) (fun t => (hu t).2) p
  have b := series_shift (fun t => (hv t).1) (fun t => (hv t).2) p
  let f (j : ℕ) := u (j+1) * Abel.mesh m ^ j - v (j+1) * Abel.mesh m ^ j
  have t := (mesh_mass p H).add (mesh_price q (C*E))
  have r := (Abel.mesh_mem p).1
  have l := (Abel.mesh_mem q).1
  have e (j : ℕ) : ‖f j‖ ≤ H * Abel.mesh m ^ j +
      C*E*(((j+1:ℕ):ℝ)^2 * Abel.mesh (2*m) ^ j) := by
    unfold f
    rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_pos (pow_pos r j)]
    rcases lt_or_ge j M with y|y
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (h j y) (by positivity))
        (by positivity)
    have d : |u (j+1)-v (j+1)| ≤ ((j+1:ℕ):ℝ)^2*C := by
      rw [abs_le]
      constructor <;> linarith only [(hu (j+1)).1,(hv (j+1)).1,(hu (j+1)).2,(hv (j+1)).2]
    exact le_add_of_nonneg_of_le (by positivity) ((mul_le_mul d
      (mesh_half p _ _ y) (by positivity) (by positivity)).trans_eq (by unfold E; ring))
  have y := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) e t.summable
  have x := (norm_tsum_le_tsum_norm y).trans ((y.tsum_le_tsum e t.summable).trans_eq t.tsum_eq)
  rw [Real.norm_eq_abs] at x
  rw [Abel.geometric,Abel.geometric,← mul_sub,← a.tsum_sub b,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left x (sq_nonneg _)).trans ?_
  have g : 1+Abel.mesh (2*m) ≤ 2 := by linarith [(Abel.mesh_mem q).2]
  push_cast
  have o : 0 < (m:ℝ) := by positivity
  change _ ≤ H/m + 16*C*m*E
  field_simp
  linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ C*E*(m:ℝ)^2)]



end Pin

end PD3
