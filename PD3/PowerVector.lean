module

public import PD3.PowerContact

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {ι : Type} [Fintype ι] (ρ : ι → ℝ)

def quad (u : ι → ℝ) := ∑ i, ρ i * u i ^ 2
def pair (u v : ι → ℝ) := ∑ i, ρ i * u i * v i

theorem quad_diff (u v : ι → ℝ) :
    quad ρ (u - v) = quad ρ u - 2 * pair ρ u v + quad ρ v := by
  unfold quad pair
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem pair_diff (u v : ι → ℝ) : pair ρ (u-v) v = pair ρ u v - quad ρ v := by
  unfold pair quad
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

variable {ρ} (p : ∀ i, 0 ≤ ρ i)
include p

theorem qpos (u : ι → ℝ) : 0 ≤ quad ρ u :=
  sum_nonneg fun i _ => mul_nonneg (p i) (sq_nonneg _)

theorem pair_sq (u v : ι → ℝ) : pair ρ u v ^ 2 ≤ quad ρ u * quad ρ v := by
  exact Gap.Probe.weighted_cauchy univ _ _ _
    (fun i => mul_nonneg (p i) (sq_nonneg (u i)))
    (fun i => mul_nonneg (p i) (sq_nonneg (v i))) (fun i _ => le_of_eq (by ring))

theorem pair_upper (u v : ι → ℝ) : pair ρ u v ≤ quad ρ u / 4 + quad ρ v := by
  unfold pair quad
  rw [div_eq_mul_inv,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_nonneg (p i) (sq_nonneg (u i-2*v i))]

theorem quad_add (u v : ι → ℝ) : quad ρ (u + v) ≤ 2*(quad ρ u+quad ρ v) := by
  unfold quad
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply]
  linarith only [mul_nonneg (p i) (sq_nonneg (u i-v i))]

end Current.Moment

end PD3
