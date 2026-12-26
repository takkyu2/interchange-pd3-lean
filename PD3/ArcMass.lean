module

public import PD3.CycleLoss

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current
variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]

variable (π : Equiv.Perm S) (P : Finset S) (u : S → ℝ)

theorem tail_partition :
    ∑ x ∈ P, tailFlow π P u x = ∑ x ∈ (dead π P)ᶜ, u x := by
  let V := (dead π P)ᶜ
  have s : P ⊆ V := fun _ a => mem_compl.mpr (disjoint_left.mp (dead_disjoint ..) a)
  have d : Closed π V := by intro x; simp only [V,mem_compl,dead_closed]
  let g := fun y => if y ∈ P then 0 else tailFlow π P u y
  have e (x : S) (k : x ∈ V) :
      (if x ∈ P then tailFlow π P u x else 0) =
        u x + g (π x) - g x := by
    have h : Live π P x := of_not_not (fun q => mem_compl.mp k (mem_dead.mpr q))
    by_cases b : π x ∈ P
    · simp only [g,ite_eq_left b,tail_pin b]
      split <;> ring
    simp only [g,ite_eq_right b,tail_next h b]
    split <;> ring
  have r := sum_congr (s₁ := V) rfl e
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr s,
    sum_sub_distrib,sum_add_distrib,d.sum,add_sub_cancel_right] at r
  exact r

theorem abs_arcs :
    ∑ x ∈ P, |tailFlow π P u x| ≤ ∑ x, |u x| := by
  have e (x : S) (_ : x ∈ P) : |tailFlow π P u x| ≤ tailFlow π P (fun y => |u y|) x :=
    abs_sum_le_sum_abs ..
  refine (sum_le_sum e).trans ?_
  rw [tail_partition]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

omit [Fintype S] [DecidableEq S] in
theorem square_mass : ∑ x ∈ P, u x ^ 2 ≤ (∑ x ∈ P, |u x|)^2 := by
  rw [_root_.sq,sum_mul]
  refine sum_le_sum fun x m => ?_
  rw [← sq_abs,_root_.sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun y _ => abs_nonneg (u y)) m)
    (abs_nonneg _)

theorem arcs_le_mass (g : S → S → ℝ) :
    arcSum π P g ≤ (∑ x, |g x (π x)|)^2 :=
  (square_mass P _).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    (abs_arcs π P (fun x => g x (π x))) 2)
end Current

end PD3
