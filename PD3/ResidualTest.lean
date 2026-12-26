module

public import PD3.Empirical

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {S : Finset I} {ρ : Equiv.Perm I} {b c : I → R3} {u : ℝ}

open Stein Real
variable {x : (Fin k → ℝ) → ℝ} {δ : ℝ}

omit [DecidableEq I] in
theorem sum_lip {f g : I → ℝ} (r : 0 ≤ u) (h : ∀ i, |f i-g i| ≤ u) (S : Finset I) :
    |(∑ i ∈ S, f i) - ∑ i ∈ S, g i| ≤ vol I * u := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [sum_const,nsmul_eq_mul,vol]
  gcongr
  exact card_le_univ _

theorem trial_lip (S : Finset I) (x : (Fin k → ℝ) → ℝ) (ζ : Fin k → R3)
    (ρ : Equiv.Perm I) (r : 0 ≤ u) (h : ∀ i d, |b i d-c i d| ≤ u) :
    |trial S x (project ζ b) ρ - trial S x (project ζ c) ρ| ≤
      vol (Fin k) * (vol I * (radius ζ * u)) := by
  unfold trial
  refine (abs_cos_sub_cos_le ..).trans ?_
  rw [add_sub_add_right_eq_sub]
  have q := radius_pos ζ
  have t : 0 ≤ vol I := Nat.cast_nonneg _
  exact sum_lip (by positivity) (fun a => sum_lip (by positivity) (project_lip ζ r h a)
    (byRank S ρ k a)) univ

omit [DecidableEq I] in
theorem matrix_lip (S : Finset I) (ζ : Fin k → R3) (r : 0 ≤ u)
    (h : ∀ i d, |b i d-c i d| ≤ u) (i j : Fin k) :
    |matrix S (clamped ζ b) i j - matrix S (clamped ζ c) i j| ≤ vol I * (2 * (radius ζ * u)) := by
  have a (j : Fin k) (l : I) : |clamped ζ b j l - clamped ζ c j l| ≤ radius ζ * u :=
    (truncate_lip ..).trans (project_lip ζ r h j l)
  have q := radius_pos ζ
  apply sum_lip (by positivity)
  intro l
  refine (abs_sub_le _ (clamped ζ c i l * clamped ζ b j l) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (truncate_unit zero_le_one _)).trans
    (a i l)) ((mul_le_of_le_one_left (abs_nonneg _) (truncate_unit zero_le_one _)).trans (a j l))

theorem bridge_lip {G H : Fin k → Fin k → ℝ} (S : Finset I) (ρ : Equiv.Perm I)
    (h : ∀ i j, |G i j-H i j| ≤ u) :
    |bridgeQuad (props S ρ k) G - bridgeQuad (props S ρ k) H| ≤
      vol (Fin k) * (vol (Fin k) * (4 * u)) := by
  have z (i : Fin k) := subset S ρ i.val
  rw [← rank_form,← rank_form,← mask_form (h := byRank S ρ k) z,
    ← mask_form (h := byRank S ρ k) z,quadratic_sub]
  exact quadratic_bound (fun i j => by
    unfold mask
    rw [abs_of_nonneg (ind_mem _).1]; exact (ind_mem _).2) h

def rate (ζ : Fin k → R3) (m : ℝ) :=
  vol (Fin k) * (m*radius ζ) + vol (Fin k) * (vol (Fin k) * (4 * (m * (2 * radius ζ))))

theorem residual_smooth (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ) :
    Smooth (residual (I := I) ζ x) (rate ζ (vol I)) := by
  intro S ρ _ b _ c u r a
  have z (i d) : |b i d-c i d| ≤ u := (le_add_of_nonneg_left (abs_nonneg _)).trans (a i d)
  have l := trial_lip S x ζ ρ r z
  have m := bridge_lip S ρ (matrix_lip S ζ r z)
  unfold residual forecast
  rw [sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add l (le_trans ?_ m)).trans_eq (by unfold rate; ring))
  rw [← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (damp_lip ..)

end Blocks

end PD3
