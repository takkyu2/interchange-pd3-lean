module

public import PD3.Discount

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


variable (h : Grounded c p P) (a : 0 ≤ r)
include h a

theorem inverse (A : Finset S) {u : S → ℝ} (b : ∀ x ∈ P, u x = 0) (y : S) :
    ∑ x, mat c p P A r u x * kernel c p P A r y x = u y := by
  suffices (∑ x, mat c p P A r u x • (fun z => kernel c p P A r z x)) = u by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun this y
  apply injective h a A
  simp only [map_sum,map_smul,equation h a]
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  by_cases t : z ∈ P
  · simp [mat,t,b z t]
  simp [t,ind]

theorem resolvent (A : Finset S) (x y : S) :
    entry c p P x y - kernel c p P A r x y =
      r * ∑ z ∈ A, entry c p P x z * kernel c p P A r z y := by
  have g := entry_solution h (u := fun z => kernel c p P A r z y)
    (fun _ b => boundary h a A y b) x
  have q (z) : (kernel c p P A r z y - transition c p (fun u => kernel c p P A r u y) z) *
      entry c p P x z =
      ind (z = y) * entry c p P x z -
      (if z ∈ A then r * (entry c p P x z * kernel c p P A r z y) else 0) := by
    by_cases b : z ∈ P
    · simp [entry_pin h b]
    rw [eq_sub_of_add_eq (poisson h a A y b)]
    split <;> ring
  simp only [q,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum] at g
  have e : (∑ z, ind (z = y) * entry c p P x z) = entry c p P x y := by simp [ind]
  rw [e] at g
  linarith


theorem commuting (A : Finset S) (y : S) :
    (joint p).E (fun w => kernel c p P A r y ((c.perm w).symm y)) =
    (joint p).E (fun w => kernel c p P A r (c.perm w y) y) := by
  by_cases b : y ∈ P
  · simp [opposite h a A _ b,boundary h a A _ b]
  let u := fun z => ind (z = y)
  have e := inverse h a A (u := u) (by
    intro z hz
    exact ind_false (fun t => b (t ▸ hz))) y
  have k (w) :
      (∑ x, ind (c.perm w x = y) * kernel c p P A r y x) =
        kernel c p P A r y ((c.perm w).symm y) := by
    simp [ind,← Equiv.eq_symm_apply]
  have l (x) : mat c p P A r u x * kernel c p P A r y x =
      (if x = y then kernel c p P A r y y + (if y ∈ A then r * kernel c p P A r y y else 0)
        else 0) - (joint p).E (fun w => ind (c.perm w x = y) * kernel c p P A r y x) := by
    rw [Law.mul_const]
    by_cases t : x = y
    · subst x
      simp only [mat,LinearMap.coe_mk,AddHom.coe_mk,b,↓reduceIte,transition,u,ind_true trivial]
      split <;> ring
    by_cases d : x ∈ P
    · simp [opposite h a A _ d,t]
    simp only [mat,LinearMap.coe_mk,AddHom.coe_mk,d,t,↓reduceIte,transition,u,ind_false not_false]
    split <;> ring
  rw [sum_congr rfl (fun x _ => l x),sum_sub_distrib,← Law.sum _ _
    (fun x w => ind (c.perm w x = y) * kernel c p P A r y x)] at e
  simp only [sum_ite_eq',mem_univ,↓reduceIte,k,u,ind_true trivial] at e
  have m := poisson h a A y b
  rw [ind_true rfl,transition] at m
  linarith


end Damped

end Current

end PD3
