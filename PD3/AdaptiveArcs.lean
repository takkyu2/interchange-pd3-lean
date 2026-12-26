module

public import PD3.TotalCharge

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Real Pin TraceArc Gap.Wind
variable {s : ℝ} {n t j i : ℕ} {x : Loc} {ω : Ω}


def visited (f : Loc → Loc) (x : Loc) (t : ℕ) := (range t).image (fun a => f^[a] x)

theorem sub_visit (hx : x ∈ sites 3 n) (t : ℕ) :
    visited (box s n ω) x t ⊆ sites 3 n := by
  intro z hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  exact iterate_mem (box_mem s n ω) hx a

theorem simple_visit (hx : x ∈ sites 3 n) (ht : t ≤ life s n x ω) :
    (S s n ω x t 0:ℝ)^2 ≤ ∑ y ∈ visited (box s n ω) x t, price s n ω y := by
  have z : 0 < life s n x ω := card_pos.mpr ⟨x,self_mem _ hx⟩
  have h := (duration s n ω hx (t-1)).mpr (by omega)
  have d : Set.InjOn (fun i => (box s n ω)^[i] x) ↑(range t) :=
    (initial_inj (box_inj s n ω) h).mono (Finset.coe_subset.mpr (range_mono (by omega)))
  rw [visited,sum_image d]
  exact simple_price hx ht

/-- One random majorant works simultaneously for all disjoint simple arcs,
including collections chosen after seeing the entire clock history. -/
theorem disjoint_price {ι : Type*} (I : Finset ι) (x : ι → Loc) (t : ι → ℕ)
    (hx : ∀ i ∈ I, x i ∈ sites 3 n) (ht : ∀ i ∈ I, t i ≤ life s n (x i) ω)
    (d : (I : Set ι).PairwiseDisjoint (fun i => visited (box s n ω) (x i) (t i))) :
    (∑ i ∈ I, (S s n ω (x i) (t i) 0:ℝ)^2) / V n ≤ total s n ω := by
  apply div_le_div_of_nonneg_right _ (V_pos n).le
  refine (sum_le_sum fun i hi => simple_visit (hx i hi) (ht i hi)).trans ?_
  rw [← sum_biUnion d]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => price_nn ..
  intro y hy
  obtain ⟨i,hi,g⟩ := mem_biUnion.mp hy
  exact sub_visit (hx i hi) _ g

theorem max_price (s : ℝ) (n : ℕ) (ω : Ω) :
    maximum s n 0 ω ^ 2 / V n ≤ total s n ω := by
  obtain ⟨x,h,t,b,e⟩ := max_eq s n 0 ω
  rw [e,sq_abs]
  exact div_le_div_of_nonneg_right ((simple_visit h b).trans
    (sum_le_sum_of_subset_of_nonneg (sub_visit h _) (fun _ _ _ => price_nn ..))) (V_pos n).le

end Dyadic

end PD3
