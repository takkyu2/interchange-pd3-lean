module

public import PD3.CoarsePieces

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current
variable {S : Type} [DecidableEq S] [Fintype S]
  {π : Equiv.Perm S} {P Q U : Finset S} {x : S} (f : S → ℝ)

theorem retained_total (π : Equiv.Perm S) (Q : Finset S) :
    ∑ y, (retained π Q f y)^2 = arcSquares π Q f := by
  simp only [retained,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,
    filter_mem_eq_inter,univ_inter,arcSquares]

/-- Removing pins can only join pieces. The loss depends on the
number removed, regardless of how many remain. -/
theorem coarsen (π : Equiv.Perm S) (sub : P ⊆ Q) {a : ℝ}
    (b : ((Q \ P).card:ℝ)+1 ≤ a) : scatter π P f ≤ a * scatter π Q f := by
  have h : 1 ≤ a := by linarith only [b,Nat.cast_nonneg (α := ℝ) (Q \ P).card]
  refine (add_le_add (compress_loops f π b) (compress_arcs f π sub b)).trans ?_
  rw [add_assoc,← mul_add,sum_add_sum_compl,retained_total,scatter,mul_add]
  exact add_le_add (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) h) le_rfl

theorem scatter_mass (π : Equiv.Perm S) (P : Finset S) :
    scatter π P f ≤ 2*(∑ y, |f y|)^2 := by
  have s : ∑ U ∈ internal π P, |∑ y ∈ U, f y| ≤ ∑ y, |f y| := by
    refine (sum_le_sum (fun _ _ => abs_sum_le_sum_abs ..)).trans ?_
    rw [internal_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  have c : cycleSquares π P f ≤ (∑ y, |f y|)^2 := (square_mass _ _).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) s _)
  rw [two_mul]
  exact add_le_add c ((square_mass _ _).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (abs_arcs π P f) _))

variable {G : Type} [DecidableEq G]

theorem scatter_measured (c : Wiring S G) (P : Finset S) (g : S → S → ℝ) (w : G → Bool) :
    scatter (c.perm w) P (row c g w) ≤ measured c P g w :=
  add_le_add (le_add_of_nonneg_left (sq_nonneg _)) le_rfl

end Current

end PD3
