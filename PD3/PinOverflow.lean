module

public import PD3.PinComparison

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open MeshLift Current Toth34.Route
set_option synthInstance.maxSize 512
variable {s p : ℝ} {n j : ℕ} {ω : Ω} {x : Point 3 n} {P : Finset (Point 3 n)}

open Gap.Wind Real
variable {a : ℝ}

def quota (n : ℕ) := √(V n) / 2

theorem quota_square (n : ℕ) : 4 * quota n ^ 2 = V n := by
  rw [quota,div_pow,sq_sqrt (V_pos n).le]
  ring

theorem overflow (hp : p ∈ Set.Icc 0 1) (x : 4*(V n*p) ≤ quota n) :
    (chooseSet (Point 3 n) p).prob (fun A => quota n < (A.card:ℝ)) ≤ exp (-quota n/2) := by
  rw [Law.prob,chooseSet,marks_E]
  apply Flags.too_many hp.1 hp.2 (univ : Finset (Point 3 n))
  rw [card_univ,Fintype.card_coe,size_eq]
  exact x

theorem crude_nonneg (s : ℝ) (n : ℕ) : 0 ≤ crudeFlux s n := by
  have := V_pos n
  unfold crudeFlux expBound
  positivity

theorem mean_quota (hs : 0 < s) (hp : p ∈ Set.Icc 0 1) (x : 4*(V n*p) ≤ quota n)
    (b : 0 ≤ a) (u : ∀ A : Finset (Point 3 n), 4*(A.card:ℝ)^2 ≤ V n → flux s A ≤ a) :
    mean s p n 0 ≤ a + crudeFlux s n * exp (-quota n/2) := by
  have k (A : Finset (Point 3 n)) :
      flux s A ≤ a + crudeFlux s n * ind (quota n < (A.card:ℝ)) := by
    by_cases e : quota n < (A.card:ℝ)
    · rw [ind_true e,mul_one]
      exact le_add_of_nonneg_of_le b (flux_crude hs A)
    rw [ind_false e,mul_zero,add_zero]
    exact u A ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (not_lt.mp e) _) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
        (quota_square n))
  refine (mean_le_flux hs p n).trans (((chooseSet _ p).mono k).trans ?_)
  rw [Law.add,Law.const,Law.const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (overflow hp x) (crude_nonneg ..))

theorem quota_rapid : Rapid (fun n => exp (-quota n / 2)) := by
  have z (n) : sideR n ≤ √(V n) := by
    apply le_sqrt_of_sq_le
    rw [vol_cube]
    exact pow_le_pow_right₀ (by linarith [sideR_ge n]) (by decide)
  simp only [neg_div]
  apply rapid_exp
  intro k
  filter_upwards [((slow_const 4).mul ((slow_const (k:ℝ)).mul slow_log)).lt_side] with n h
  unfold quota
  linarith only [z n,(le_abs_self _).trans h.le]

theorem crude_rate (s : ℝ) : Moderate (crudeFlux s) :=
  ((mod_const 2).mul mod_volume).mul
    ((mod_const _).mul (mod_volume.mul (mod_const _)))

end Pin

end PD3
