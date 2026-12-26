module

public import PD3.Spectrum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}

theorem sumCost_le (G : Ground X) (p : 0 ≤ M) (d τ : ℕ) (F : (X → ℝ) → ℝ) {A H : ℝ}
    (a : F (fun _ => 1) ≤ A) (h : 0 ≤ H)
    (b : ∀ i ≤ τ, d ≤ 2^i → (∑ x, F (Tent.weight G (2^i) x)) ≤ H) :
    sumCost G M d τ F ≤ A + M * ((τ+1:ℝ)*H) := by
  rw [split_cost]
  refine add_le_add a (mul_le_mul_of_nonneg_left ?_ p)
  refine (sum_le_card_nsmul _ _ H ?_).trans_eq ?_
  · intro i k
    split
    · exact b i (Nat.le_of_lt_succ (mem_range.mp k)) (by assumption)
    exact h
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem sumCost_ge (G : Ground X) (p : 0 ≤ M) (d τ : ℕ) (F : (X → ℝ) → ℝ)
    (b : ∀ u, 0 ≤ F u) :
    F (fun _ => 1) ≤ sumCost G M d τ F := by
  rw [split_cost]
  exact le_add_of_nonneg_right (mul_nonneg p (sum_nonneg fun _ _ => by
    split
    · exact sum_nonneg fun _ _ => b _
    exact le_rfl))

theorem missing (G : Ground X) (p : 0 ≤ M) (τ : ℕ) (F : (X → ℝ) → ℝ)
    (u : 0 ≤ F (fun _ => 1)) {L : ℝ} (a : 0 ≤ L)
    (b : ∀ i ≤ τ, 2^i ≤ d → (∑ x, F (Tent.weight G (2^i) x)) ≤ L) :
    M * (∑ i ∈ range (τ+1), ∑ x, F (Tent.weight G (2^i) x)) ≤
      M * ((τ+1:ℝ)*L) + sumCost G M d τ F := by
  rw [split_cost,add_left_comm _ (F (fun _ => 1))]
  apply le_add_of_nonneg_of_le u
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ p
  rw [show (τ+1:ℝ)*L = ∑ _ ∈ range (τ+1), L by
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one],← sum_add_distrib]
  refine sum_le_sum fun i k => ?_
  split
  · exact le_add_of_nonneg_left a
  next h =>
    rw [add_zero]
    exact b i (Nat.le_of_lt_succ (mem_range.mp k)) (le_of_not_ge h)

end Spectrum
end Gap

end PD3
