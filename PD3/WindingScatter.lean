module

public import PD3.ActualScatter

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots Current Current.PeriodFlow Grid
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m : ℕ}

open Gap Gap.Wind
variable {B J k i d t τ : ℕ} {u δ low : ℝ}

theorem physical_orbit (s : ℝ) (n : ℕ) (ω : Ω) (x : Point 3 n) :
    (orbitIn univ (physical s n ω) x).image Subtype.val =
      orbitIn (sites 3 n) (box s n ω) x.val := by
  ext y
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨r,rfl⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨Subtype.property _,r,(iterate_physical s n ω x r).symm⟩
  intro h
  obtain ⟨r,e⟩ := (mem_filter.mp h).2
  exact mem_image.mpr ⟨(physical s n ω)^[r] x,mem_filter.mpr ⟨mem_univ _,r,rfl⟩,
    (iterate_physical s n ω x r).trans e⟩

theorem physical_loops (s : ℝ) (n : ℕ) (ω : Ω) :
    (internal (physical s n ω) ∅).image (Finset.image Subtype.val) = loops s n ω := by
  rw [all_loops,cycles,loops,cycles,image_image]
  ext U
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x.val,x.property,(physical_orbit s n ω x).symm⟩
  intro h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,physical_orbit s n ω _⟩

theorem scatter_Phi (s : ℝ) (n : ℕ) (ω : Ω) :
    actualScatter (n := n) s 0 ∅ ω = Phi s n ω * V n := by
  rw [actualScatter,scatter,arcSquares,sum_empty,add_zero,cycleSquares,
    Phi,← physical_loops,sum_image (image_injective Subtype.val_injective).injOn,sum_mul]
  refine sum_congr rfl fun C _ => ?_
  rw [energy,div_mul_cancel₀ _ (V_pos n).ne',D,sum_image Subtype.val_injective.injOn,
    Finset.sum_apply,Int.cast_sum]

theorem winding_bound (b : 3 ≤ n)
    (g : RangeOK B (side n) J) (P : Profile B) (room : Room P.a J k)
    (dt : P.a.δ = 1/u^104) (cost : Costs B P.n u s δ) (hs : 8*P.s.u ≤ s)
    (w : tuned B P.n i (side n) J d t τ s low) :
    (∫ ω, Phi s n ω ∂law 3 s) ≤ flatFee (V n) B P i (side n) d t τ s δ low / V n := by
  rw [le_div_iff₀ (V_pos n),← integral_mul_const]
  simp_rw [← scatter_Phi]
  exact actual_bound b g P room dt cost hs w ∅ 0

end MeshLift

end PD3
