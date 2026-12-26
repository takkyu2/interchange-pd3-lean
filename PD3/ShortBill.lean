module

public import PD3.LoopBill

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin PD3.Dyadic
variable {s : ℝ} {n m a M i : ℕ} {ω : Ω} {C : Finset Loc}

def arcBill (s : ℝ) (n a M : ℕ) (ω : Ω) :=
  (∑ x ∈ sites 3 n, billAt s n a M ω x) / V n

theorem all_bills (s : ℝ) (n a M : ℕ) (ω : Ω) :
    shortEnergy s n M ω ≤ shortEnergy s n (2*a+1) ω + arcBill s n a M ω := by
  let D := loops s n ω
  let J := D.filter (fun C => C.card ≤ M)
  let r := fun C : Finset Loc => ∑ x ∈ C, billAt s n a M ω x
  have b (C) (hc : C ∈ J.filter (fun C => ¬C.card ≤ 2*a+1)) :
      energy s n ω C ≤ r C / V n := by
    obtain ⟨i,t⟩ := mem_filter.mp hc
    obtain ⟨h,v⟩ := mem_filter.mp i
    exact div_le_div_of_nonneg_right (loop_bill h (not_le.mp t) v) (V_pos n).le
  have y := sum_le_sum b
  rw [← sum_div] at y
  have e := (sum_filter_add_sum_filter_not J (fun C => C.card ≤ 2*a+1)
    (energy s n ω)).symm
  refine e.le.trans (add_le_add ?_ (y.trans ?_))
  · exact sum_le_sum_of_subset_of_nonneg
      (fun C h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      (fun _ _ _ => energy_nonneg ..)
  rw [arcBill,← regroup (box_inj ..) (box_mem s n ω)]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
    ((filter_subset ..).trans (filter_subset ..))
    (fun _ _ _ => sum_nonneg fun _ _ => bill_nn ..)) (V_pos n).le

end Gap.Wind

end PD3
