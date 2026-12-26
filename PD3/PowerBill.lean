module

public import PD3.PowerCut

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

def bill (z : S) := if z ∈ P then arcSize c P ρ g w z ^ (e+1) else 0

def fee (l : ℝ) (x y : S) :=
  if tip (c.perm w) P y = x ∧ y ≠ x then
    joinBill e l (arcSize c P ρ g w x) (arcSize c P ρ g w y) else 0

omit [Fintype G] in
theorem bill_total :
    ∑ z, bill c P ρ g w e z = ∑ z ∈ P, arcSize c P ρ g w z ^ (e+1) := by
  simp only [bill,← sum_filter,filter_mem_eq_inter,univ_inter]

omit [Fintype S] [Fintype G] in
theorem bill_inter (U : Finset S) :
    ∑ z ∈ U, bill c P ρ g w e z = ∑ z ∈ U ∩ P, arcSize c P ρ g w z ^ (e+1) := by
  simp only [bill,← sum_filter,filter_mem_eq_inter]

omit [Fintype S] [Fintype G] in
theorem fee_pos (a : 0 ≤ l) (q : ∀ i, 0 ≤ ρ i) (x y : S) : 0 ≤ fee c P ρ g w e l x y := by
  unfold fee
  split
  · exact joinBill_pos e a (qpos q _) (qpos q _)
  exact le_rfl

omit [Fintype G] in
theorem arc_bill (a : 0 ≤ l) (q : ∀ i, 0 ≤ ρ i) (b : x ∈ P) (k : y ∈ P.erase x) :
    l * arcSize c (P.erase x) ρ g w y ^ (e+1) ≤
      l * tailFlow (c.perm w) (P.erase x) (bill c P ρ g w e) y + fee c P ρ g w e l x y := by
  rw [Parts.flow _ k,bill_inter]
  have r (i) := tail_join (c.perm w) (erase_subset x P) k (row c (g i) w)
  by_cases h : x ∈ inputs (c.perm w) (P.erase x) y
  · have t := two_roots b k h
    have n := (mem_erase.mp k).1
    have d : stepFlow c (P.erase x) g w y = stepFlow c P g w x + stepFlow c P g w y := by
      funext i
      exact (r i).trans (by rw [t,sum_insert (by simpa using n.symm),sum_singleton]; rfl)
    rw [t,sum_insert (by simpa using n.symm),sum_singleton,fee,ite_eq_left ⟨meet_tip b k h,n⟩]
    unfold arcSize
    rw [d]
    linarith only [join_vector ρ e a q (stepFlow c P g w x) (stepFlow c P g w y)]
  have t := only_root k h
  have d : stepFlow c (P.erase x) g w y = stepFlow c P g w y :=
    funext fun i => (r i).trans (by rw [t,sum_singleton];rfl)
  rw [t,sum_singleton,arcSize,d]
  exact le_add_of_nonneg_right (fee_pos c P ρ g w e a q x y)

end Current.Moment

end PD3
