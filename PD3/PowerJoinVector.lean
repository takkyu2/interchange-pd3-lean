module

public import PD3.PowerJoin

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {ι : Type} [Fintype ι] (ρ : ι → ℝ)

theorem size_sum (u v : ι → ℝ) :
    quad ρ (u+v) = quad ρ u + 2*pair ρ u v + quad ρ v := by
  unfold quad pair
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring

theorem join_vector {l : ℝ} (e : ℕ) (a : 0 ≤ l) (q : ∀ i, 0 ≤ ρ i) (u v : ι → ℝ) :
    l * (quad ρ (u+v)^(e+1) - (quad ρ u^(e+1) + quad ρ v^(e+1))) ≤
      joinBill e l (quad ρ u) (quad ρ v) := by
  have h (z w : ι → ℝ) (k : quad ρ w ≤ quad ρ z) :=
    join_large e a (qpos q z) (qpos q w) k (quad_add q z w) (pair_sq q z w)
      (size_sum ρ z w) (qpos q _)
  rcases le_total (quad ρ v) (quad ρ u) with k|k
  · exact h u v k
  have d : joinBill e l (quad ρ u) (quad ρ v) = joinBill e l (quad ρ v) (quad ρ u) := by
    unfold joinBill
    ring
  rw [add_comm u,add_comm (_ ^ _),d]
  exact h v u k

end Current.Moment

end PD3
