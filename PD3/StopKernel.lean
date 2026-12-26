module

public import PD3.ResolventPath
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

namespace Damped
variable {A U V Z : Finset S} {r : ℝ} {x y : S}

/-- The weighted first output at a killed state. Setting the boundary
to one at z and zero elsewhere determines all interior values. -/
def landed (c : Wiring S G) (p : G → Law Bool) (P A : Finset S)
    (r : ℝ) (x z : S) :=
  invFun (mat c p P A r) (fun u => if u ∈ P then ind (u = z) else 0) x

variable (h : Grounded c p P) (a : 0 ≤ r)
include h a

theorem positive_solution {f : S → ℝ} (b : ∀ z, 0 ≤ mat c p P A r f z)
    (x : S) : 0 ≤ f x := by
  let g := fun y => if y ∈ P then f y else 0
  have k (y) : 0 ≤ g y := by
    by_cases t : y ∈ P
    · simpa [mat,t,g] using b y
    simp [g,t]
  have d (y) (t : y ∈ P) : (f-g) y = 0 := by simp [g,t]
  have m (y) : 0 ≤ mat c p P A r (f-g) y := by
    by_cases t : y ∈ P
    · simp [mat,t,d y t]
    rw [map_sub,Pi.sub_apply]
    apply sub_nonneg.mpr
    apply le_trans _ (b y)
    have n : 0 ≤ transition c p g y := (joint p).nonneg_E fun _ => k _
    have j : g y = 0 := by simp [g,t]
    simp [mat,t,j,n]
  have e : 0 ≤ (f-g) x := by
    rw [← inverse h a A d]
    exact sum_nonneg fun y _ => mul_nonneg (m y) (nonneg h a A x y)
  exact (k x).trans (sub_nonneg.mp e)

theorem landed_eq (A : Finset S) (z : S) :
    mat c p P A r (fun x => landed c p P A r x z) =
      fun u => if u ∈ P then ind (u = z) else 0 :=
  rightInverse_invFun (LinearMap.injective_iff_surjective.mp (injective h a A)) _

theorem at_stop (A : Finset S) (z : S) (b : x ∈ P) :
    landed c p P A r x z = ind (x = z) := by
  simpa [mat,b] using congrFun (landed_eq h a A z) x

theorem transport (A : Finset S) (z : S) (b : x ∉ P) :
    transition c p (fun y => landed c p P A r y z) x =
    landed c p P A r x z + (if x ∈ A then r * landed c p P A r x z else 0) := by
  have k := congrFun (landed_eq h a A z) x
  simp only [mat,LinearMap.coe_mk,AddHom.coe_mk,b,↓reduceIte] at k
  linarith

theorem landed_nonneg (A : Finset S) (x z : S) : 0 ≤ landed c p P A r x z := by
  refine positive_solution h a (A := A) (f := fun y => landed c p P A r y z) ?_ x
  intro y
  simp only [landed_eq h a]
  split
  · exact (ind_mem _).1
  exact le_rfl

theorem landed_mass (A Z : Finset S) (x : S) :
    ∑ z ∈ Z, landed c p P A r x z ≤ 1 := by
  let f := (fun _ : S => (1:ℝ)) - ∑ z ∈ Z, (fun y => landed c p P A r y z)
  have d (y) : 0 ≤ mat c p P A r f y := by
    unfold f
    rw [map_sub,map_sum,Pi.sub_apply]
    simp only [landed_eq h a,Finset.sum_apply]
    by_cases e : y ∈ P
    · simp only [mat,LinearMap.coe_mk,AddHom.coe_mk,e,↓reduceIte,sub_nonneg]
      by_cases w : y ∈ Z
      · rw [sum_eq_single (s := Z) (f := fun z => ind (y=z)) y
          (fun t _ n => ind_false (Ne.symm n)) (by simp [w]),ind_true rfl]
      rw [sum_eq_zero (f := fun z => ind (y=z)) (fun t ht => ind_false (show y ≠ t from fun k => w (k ▸ ht)))]
      exact zero_le_one
    simp [mat,e,transition,Law.const]
    split <;> simp [a]
  have k := positive_solution h a d x
  simpa [f,Finset.sum_apply] using k

theorem landed_one (A : Finset S) (x z : S) : landed c p P A r x z ≤ 1 := by
  simpa using landed_mass h a A {z} x

end Damped

end Current

end PD3
