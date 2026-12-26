module

public import PD3.SubpowerMean

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open MeshLift Current Toth34.Route
set_option synthInstance.maxSize 512
variable {s p : ℝ} {n j : ℕ} {ω : Ω} {x : Point 3 n} {P : Finset (Point 3 n)}

theorem val_image (P : Finset (Point 3 n)) (x : Point 3 n) :
    x.val ∈ P.image Subtype.val ↔ x ∈ P := by
  rw [mem_image]
  exact ⟨fun ⟨y,h,e⟩ => (show y = x from Subtype.ext e) ▸ h,fun h => ⟨x,h,rfl⟩⟩

theorem physical_arc (s : ℝ) (n : ℕ) (ω : Ω) (x : Point 3 n) (j : ℕ)
    (P : Finset (Point 3 n)) :
    arc (box s n ω) x.val j (P.image Subtype.val) ↔
      x ∈ P ∧ lag (physical s n ω) P x = j := by
  rw [arc_iff,val_image]
  simp only [← iterate_physical,val_image]
  constructor
  · rintro ⟨a,b,c⟩
    have e : lag (physical s n ω) P x ≤ j := lag_le («π» := physical s n ω) (x := x) (k := j) b
    exact ⟨a,le_antisymm e (le_of_not_gt (fun z =>
      c _ z (pin_live (physical s n ω) a).mem))⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,(pin_live (physical s n ω) a).mem,fun k v =>
    before_lag (k := k) («π» := physical s n ω) (x := x) (P := P) v⟩

theorem tail_eq_time (s : ℝ) (n : ℕ) (ω : Ω) (x : Point 3 n)
    (P : Finset (Point 3 n)) :
    siteTerm s n 0 (lag (physical s n ω) P x + 1) x.val ω =
      tailFlow (physical s n ω) P (fun y => (lift s n ω y.val 0:ℝ)) x ^ 2 := by
  have a : Long (box s n ω) x.val 0 := fun _ h => (Nat.not_lt_zero _ h).elim
  simp only [siteTerm,ite_eq_left a,timeSq,S,Finset.sum_apply,Int.cast_sum,
    tailFlow,iterate_physical]

theorem fixed_quad (s : ℝ) (n : ℕ) (ω : Ω) (P : Finset (Point 3 n)) :
    quad s n 0 ω (P.image Subtype.val) =
    arcSquares (physical s n ω) P (fun y => (lift s n ω y.val 0:ℝ)) / V n := by
  let f (x : Loc) := ∑ j ∈ range (volumeN n),
    ind (arc (box s n ω) x j (P.image Subtype.val)) * siteTerm s n 0 (j+1) x ω
  have e : ∑ x ∈ sites 3 n, f x = ∑ x : Point 3 n, f x.val := by
    rw [← sum_attach]
    rfl
  have arr (g : Point 3 n → ℝ) : ∑ y ∈ P, g y = ∑ y, if y ∈ P then g y else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [quad,e,arcSquares,arr]
  refine congrArg (· / V n) (sum_congr rfl fun x _ => ?_)
  simp only [f,physical_arc]
  by_cases b : x ∈ P
  · have l := (pin_live (physical s n ω) b).lag_lt
    rw [Fintype.card_coe,size_eq] at l
    rw [sum_eq_single_of_mem _ (mem_range.mpr l)]
    · rw [ind_true (And.intro b rfl),one_mul,ite_eq_left b,tail_eq_time]
    intro j _ hj
    rw [ind_false (fun h => hj h.2.symm),zero_mul]
  simp [b,ind]

end Pin

end PD3
