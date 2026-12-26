module

public import PD3.ClockLeg
public import Toth34.Network
public import PD3.WindingTrace

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots Current Grid
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m : ℕ}

def plane (n : ℕ) (d : Fin 3) (z : ℤ) : Finset (Point 3 n) :=
  univ.filter fun x => x.val d = z

def outer (n : ℕ) (d : Fin 3) := plane n d (lo n) ∪ plane n d (hi n)
def inner (n : ℕ) (d : Fin 3) := plane n d (-1) ∪ plane n d 0

theorem area (n : ℕ) (d : Fin 3) (z : ℤ) : (plane n d z).card ≤ (n+3)^2 := by
  let A := fun j : Fin 3 => if j = d then ({z} : Finset ℤ) else Icc (lo n) (hi n)
  have a : (Icc (lo n) (hi n)).card = n+3 := by rw [Int.card_Icc,hi]; omega
  have q : (Fintype.piFinset A).card = (n+3)^2 := by
    rw [Fintype.card_piFinset,← prod_erase_mul _ _ (mem_univ d)]
    have e : (∏ i ∈ univ.erase d, (A i).card) = ∏ _i ∈ univ.erase d, (n+3) := by
      refine prod_congr rfl (fun i g => ?_)
      simp [A,(mem_erase.mp g).1,a]
    rw [e,prod_const,card_erase_of_mem (mem_univ d)]
    simp [A]
  have b : (plane n d z).image Subtype.val ⊆ Fintype.piFinset A := by
    intro y hy
    obtain ⟨x,b,rfl⟩ := mem_image.mp hy
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases e : i = d
    · simp [A,e,(mem_filter.mp b).2]
    simpa [A,e] using sites_mem.mp x.property i
  simpa only [card_image_of_injective _ Subtype.val_injective,q] using card_le_card b

theorem in_outer (d : Fin 3) (x : Point 3 n) :
    x ∈ outer n d ↔ x.val d = lo n ∨ x.val d = hi n := by simp [outer,plane]

theorem in_inner (d : Fin 3) (x : Point 3 n) :
    x ∈ inner n d ↔ x.val d = -1 ∨ x.val d = 0 := by simp [inner,plane]

theorem areas (n : ℕ) (d : Fin 3) :
    (outer n d).card ≤ 2*(n+3)^2 ∧ (inner n d).card ≤ 2*(n+3)^2 := by
  rw [two_mul]
  exact ⟨(card_union_le _ _).trans (Nat.add_le_add (area ..) (area ..)),
    (card_union_le _ _).trans (Nat.add_le_add (area ..) (area ..))⟩


theorem separation (b : 3 ≤ n) (d : Fin 3) {x y : Point 3 n}
    (e : x ∈ outer n d) (g : y ∈ inner n d) : n+3 ≤ 8*gap x y := by
  obtain ⟨v,a,c⟩ := Nat.find_spec (possible x y)
  change Close (gap x y) x.val v at c
  have t := abs_le.mp (c d)
  have q := same.mp (a.trans (canonical_project y).symm) d
  rw [in_outer] at e
  rw [in_inner] at g
  unfold hi lo at e
  rcases lt_trichotomy (v d) (y.val d) with z|z|z
  · have := Int.le_of_dvd (sub_pos.mpr z) (Int.modEq_iff_dvd.mp q)
    omega
  · omega
  have := Int.le_of_dvd (sub_pos.mpr z) (Int.modEq_iff_dvd.mp q.symm)
  omega

def raised (n : ℕ) (z : ℤ) : ℤ := if z < 0 then z + (n+3:ℤ) else z

theorem covariant (d : Fin 3) (e : Link 3 n) :
    let x := (bond e).x
    let y := (bond e).y
    (x ∉ outer n d ∨ y ∉ outer n d →
       ind (e.val.2 = d) = (y.val d : ℝ) - x.val d) ∧
    (x ∉ inner n d ∨ y ∉ inner n d →
       ind (e.val.2 = d) = (raised n (y.val d):ℝ) - raised n (x.val d)) := by
  dsimp only
  by_cases h : e.val.2 = d
  · have k := advances e.property
    rw [h] at k
    change (bond e).y.val d - (bond e).x.val d = 1 ∨
      (bond e).x.val d - (bond e).y.val d = (n:ℤ)+2 at k
    have r := sites_mem.mp (bond e).x.property d
    have t := sites_mem.mp (bond e).y.property d
    simp only [ind_true h,in_outer,in_inner]
    unfold hi lo at *
    constructor
    · intro w
      exact_mod_cast (show (1:ℤ) = (bond e).y.val d - (bond e).x.val d by omega)
    intro w
    exact_mod_cast (show (1:ℤ) = raised n ((bond e).y.val d) - raised n ((bond e).x.val d)
      by unfold raised; split_ifs <;> omega)
  have g : (bond e).y.val d = (bond e).x.val d := by
    change endpoint n e.val d = e.val.1 d
    simp [endpoint,Ne.symm h]
  simp [g,h]


end MeshLift

end PD3
