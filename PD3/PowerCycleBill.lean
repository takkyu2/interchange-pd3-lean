module

public import PD3.PowerBill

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

omit [Fintype G] in
theorem cycle_bill (q : ∀ i, 0 ≤ ρ i) (h : U ∈ internal (c.perm w) (P.erase x)) :
    cycleSize c ρ g w U ^ (e+1) ≤
      (if U ∈ internal (c.perm w) P then cycleSize c ρ g w U ^ (e+1) else 0) +
      ∑ z ∈ U, bill c P ρ g w e z := by
  rw [bill_inter]
  by_cases m : U ∈ internal (c.perm w) P
  · rw [ite_eq_left m]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => pow_nonneg (qpos q _) _)
  rw [ite_eq_right m,zero_add]
  obtain ⟨r,k⟩ := internal_iff.mp h
  have n : ¬ U ⊆ dead (c.perm w) P := fun v => m (internal_iff.mpr ⟨v,k⟩)
  have u : U ∩ P = {x} := by
    refine Subset.antisymm ?_ ?_
    · intro y b
      obtain ⟨a,p⟩ := mem_inter.mp b
      exact mem_singleton.mpr (of_not_not fun j => disjoint_left.mp (dead_disjoint ..)
        (mem_erase.mpr ⟨j,p⟩) (r a))
    have o : ¬ Disjoint P U := fun g => n (k.1.sub_dead g)
    obtain ⟨y,p,b⟩ := not_disjoint_iff.mp o
    have d : y = x := of_not_not fun j => disjoint_left.mp (dead_disjoint ..)
      (mem_erase.mpr ⟨j,p⟩) (r b)
    exact singleton_subset_iff.mpr (d ▸ mem_inter.mpr ⟨b,p⟩)
  rw [u,sum_singleton]
  have d : flow c g w U = stepFlow c P g w x := by
    funext i
    refine (compress_cycle (row c (g i) w) k n).trans ?_
    simp only [retained,← sum_filter,filter_mem_eq_inter,u,sum_singleton]
    rfl
  rw [cycleSize,d]
  exact le_rfl

omit [Fintype G] in
theorem cycle_total (q : ∀ i, 0 ≤ ρ i) (x : S) :
    (∑ U ∈ internal (c.perm w) (P.erase x), cycleSize c ρ g w U ^ (e+1)) ≤
      (∑ U ∈ internal (c.perm w) P, cycleSize c ρ g w U ^ (e+1)) +
        ∑ z ∈ dead (c.perm w) (P.erase x), bill c P ρ g w e z := by
  refine (sum_le_sum (fun _ h => cycle_bill c P ρ g w e q h)).trans ?_
  rw [sum_add_distrib,← sum_filter,internal_sum]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg
    (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => pow_nonneg (qpos q _) _)) le_rfl

end Current.Moment

end PD3
