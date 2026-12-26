module

public import PD3.LatBand

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open Gap Gap.Wind
set_option synthInstance.maxSize 512
variable {s z : ℝ} {n t a b m M j k : ℕ}

theorem grow_eight : Tendsto (fun b : ℕ => b^8) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide) n) tendsto_id

theorem wide_decay {f : ℕ → ℝ} (h : PowerDecay f) :
    PowerDecay (fun b => f (b^8)) := by
  obtain ⟨k,p,v⟩ := h
  refine ⟨k,p,?_⟩
  filter_upwards [grow_eight.eventually v] with b l
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) l
  exact Nat.cast_le.mpr (Nat.add_le_add_right (Nat.le_self_pow (by decide) b) _)

theorem side_eight (h : 3 ≤ b) : side (b^8) < b^10 := by
  have a := Nat.pow_le_pow_left h 2
  have t := Nat.pow_le_pow_left h 8
  have l := Nat.mul_le_mul_left (b^8) a
  change b^8+3 < b^(8+2)
  rw [pow_add]; omega

theorem band_fit (b : ℕ) :
    (b^2-1)*side (b^8) ≤ volumeN (b^8) := by
  change _ ≤ side (b^8)^3
  have t : b ≤ side (b^8) := (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans (Nat.le_add_right ..)
  rw [pow_succ (side (b^8)) 2]
  exact Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (Nat.pow_le_pow_left t _))

theorem compare_eight (hs : 0 < s) (p : 3 ≤ b) (i : t ≤ b) (j : a ≤ b^2) :
    |latBefore s a t - before s (b^8) a t| ≤ 52*jumpExp s * (((b:ℝ)^4)⁻¹) := by
  have h : 0 < b := by omega
  have e : 0 ≤ jumpExp s := (Real.exp_pos _).le
  refine (lat_torus_compare hs (by positivity : 0 < b^8)
    (i.trans (Nat.le_self_pow (by decide) b)) j).trans ?_
  have a : (t:ℝ)^4 ≤ (b:ℝ)^4 := by gcongr
  push_cast
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right a (by positivity)) le_rfl) ?_
  apply le_of_eq
  field_simp
  ring

theorem at_least_square (p : 3 ≤ b) : b < b^2 := by
  have t := Nat.mul_le_mul_left b p
  rw [pow_two]
  omega

theorem cost_decay (s : ℝ) :
    PowerDecay (fun b : ℕ => 104*jumpExp s * (((b:ℝ)^4)⁻¹)) := by
  refine (PowerDecay.inv (f := fun b : ℕ => (b:ℝ)^4) 1 (by decide) ?_).prod (slow_const _)
  filter_upwards [eventually_ge_atTop 3] with b p
  rw [pow_one,sideR]
  have q := Nat.mul_le_mul_left b p
  have a := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 4)
  rw [pow_two] at a
  unfold side
  exact_mod_cast (by omega : b+3 ≤ b^4)

theorem band_decay :
    ∀ᶠ s : ℝ in atTop, ∃ z : ℕ → ℝ, PowerDecay z ∧
      ∀ᶠ b : ℕ in atTop, ∀ t : ℕ, 2 ≤ t → t ≤ b →
        latBefore s (b-1) t - latBefore s (b^2-1) t ≤ (t:ℝ)*z b := by
  filter_upwards [scale_pay,eventually_gt_atTop 0] with s h hs
  obtain ⟨z,d,u⟩ := h 1 10 (by decide)
  refine ⟨_,((wide_decay d).prod (slow_const 2)).add (cost_decay s),?_⟩
  filter_upwards [grow_eight.eventually u,eventually_ge_atTop 3] with b v p
  intro t i j
  have x := at_least_square p
  have c := v b (b^2-1) t (side_eight p) (by omega)
    (by simpa using band_fit b) i j
  have a := (abs_le.mp (compare_eight hs p j (by omega : b-1 ≤ b^2))).2
  have f := (abs_le.mp (compare_eight hs p j (Nat.sub_le (b^2) 1))).1
  have y : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have g : 0 ≤ jumpExp s := (Real.exp_pos _).le
  have w := mul_le_mul_of_nonneg_right y
    (by positivity : 0 ≤ 104*jumpExp s*((b:ℝ)^4)⁻¹)
  linarith only [a,f,w,c]



end Pin

end PD3
