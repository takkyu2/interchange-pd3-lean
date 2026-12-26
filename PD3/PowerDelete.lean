module

public import PD3.PowerCycleBill

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] (c : Wiring S G) (P : Finset S)
  (ρ : ι → ℝ) (g : ι → S → S → ℝ) (w : G → Bool)
variable {x y : S} {U : Finset S} (e : ℕ) {l : ℝ}

def charge (l : ℝ) (x : S) := ∑ y ∈ P, fee c P ρ g w e l x y

omit [Fintype G] [Fintype S] in
theorem charge_pos (a : 0 ≤ l) (q : ∀ i, 0 ≤ ρ i) (x : S) :
    0 ≤ charge c P ρ g w e l x := sum_nonneg fun y _ => fee_pos c P ρ g w e a q x y

omit [Fintype G] in
/-- Delete one pin. If the removal leaves a cycle with no other pins,
its entire contribution is retained by the cycle term. Only adjacent
*different* arcs can contribute any additional payment. -/
theorem deletion (a : 0 ≤ l) (q : ∀ i, 0 ≤ ρ i) (x : S) :
    l * (diagonal c (P.erase x) ρ g w e - diagonal c P ρ g w e) ≤
      charge c P ρ g w e l x := by
  by_cases b : x ∈ P
  case neg =>
    rw [erase_eq_of_notMem b,sub_self,mul_zero]
    exact charge_pos c P ρ g w e a q x
  have t := mul_le_mul_of_nonneg_left (cycle_total c P ρ g w e q x) a
  have r := sum_le_sum (s := P.erase x) (fun _ k => arc_bill c P ρ g w e a q b k)
  have v : (∑ y ∈ P.erase x, fee c P ρ g w e l x y) ≤ charge c P ρ g w e l x :=
    sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun y _ _ => fee_pos c P ρ g w e a q x y)
  rw [sum_add_distrib,← mul_sum,← mul_sum,tail_partition] at r
  have d := congrArg (l * ·) ((sum_add_sum_compl (dead (c.perm w) (P.erase x))
    (bill c P ρ g w e)).trans (bill_total c P ρ g w e))
  unfold diagonal
  linarith only [t,r,v,d]

end Current.Moment

end PD3
