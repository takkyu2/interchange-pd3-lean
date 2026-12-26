module

public import PD3.DualCost
public import PD3.ExitEnergy
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace Damped

variable {A : Finset S} {r : ℝ}


/-- Absorption can be charged only at the beginning of a period, so
the bounds are not proportional to the number of empty mesh slots. -/
def mat (c : Wiring S G) (p : G → Law Bool) (P A : Finset S) (r : ℝ) :
    (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun u z := if z ∈ P then u z else
    u z - transition c p u z + (if z ∈ A then r*u z else 0)
  map_add' u v := by
    funext z
    simp only [Pi.add_apply,transition,Law.add]
    split_ifs <;> ring
  map_smul' t u := by
    funext z
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,transition,Law.const_mul]
    split_ifs <;> ring

theorem work (c : Wiring S G) (p : G → Law Bool) (A : Finset S) (u : S → ℝ) (r : ℝ) :
    dissipation c p u + 2*r*(∑ z ∈ A, u z^2) =
    2*∑ z, u z * (u z - transition c p u z + (if z ∈ A then r*u z else 0)) := by
  rw [dissipation_eq]
  simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [mul_assoc,mul_sum A _ r]
  simp only [mul_left_comm _ r,sq]

theorem injective (h : Grounded c p P) (a : 0 ≤ r) (A : Finset S) :
    Injective (mat c p P A r) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  have d (z) : (if z ∈ P then u z else
      u z - transition c p u z + (if z ∈ A then r*u z else 0)) = 0 := congrFun hu z
  have m (z) : u z * (u z - transition c p u z + (if z ∈ A then r*u z else 0)) = 0 := by
    have b := d z
    split at b
    · rw [b,zero_mul]
    rw [b,mul_zero]
  have v := work c p A u r
  simp only [m,sum_const_zero,mul_zero] at v
  have e : dissipation c p u = 0 := by
    have y : 0 ≤ ∑ z ∈ A, u z ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    exact le_antisymm (by linarith [mul_nonneg a y]) (work_nonneg ..)
  apply h.injective
  rw [map_zero]
  funext z
  by_cases b : z ∈ P
  · simpa [operator,b] using d z
  have t : transition c p u z = u z := ((joint p).congr_on
    fun w hw => dissipation_zero e hw z).trans ((joint p).const _)
  simp [operator,b,t]

def kernel (c : Wiring S G) (p : G → Law Bool) (P A : Finset S) (r : ℝ) (x y : S) :=
  invFun (mat c p P A r) (fun t => if t ∈ P then 0 else ind (t = y)) x

variable (h : Grounded c p P) (a : 0 ≤ r)
include h a

theorem equation (A : Finset S) (y : S) :
    mat c p P A r (fun x => kernel c p P A r x y) =
      fun x => if x ∈ P then 0 else ind (x = y) :=
  rightInverse_invFun (LinearMap.injective_iff_surjective.mp (injective h a A)) _

theorem boundary (A : Finset S) (y : S) (b : z ∈ P) :
    kernel c p P A r z y = 0 := by
  simpa [mat,b] using congrFun (equation h a A y) z

theorem opposite (A : Finset S) (x : S) (b : z ∈ P) :
    kernel c p P A r x z = 0 := by
  suffices (fun t => kernel c p P A r t z) = 0 from congrFun this x
  apply injective h a A
  rw [equation h a,map_zero]
  funext y
  by_cases e : y = z
  · simp [e,b]
  simp [e]

theorem poisson (A : Finset S) (y : S) (b : z ∉ P) :
    kernel c p P A r z y - transition c p (fun u => kernel c p P A r u y) z +
      (if z ∈ A then r*kernel c p P A r z y else 0) = ind (z = y) := by
  simpa [mat,b] using congrFun (equation h a A y) z

end Damped


end Current

end PD3
