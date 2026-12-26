module

public import PD3.StopKernel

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

/-- Kernel decrement on adding a second stopping set. -/
def dropAt (c : Wiring S G) (p : G → Law Bool) (P A Z : Finset S)
    (r : ℝ) (x y : S) :=
  kernel c p P A r x y - kernel c p (P ∪ Z) A r x y

variable (h : Grounded c p P) (a : 0 ≤ r)
include h a

theorem factor_drop (A Z : Finset S) (x y : S) :
    dropAt c p P A Z r x y =
      ∑ z ∈ Z, landed c p (P ∪ Z) A r x z * kernel c p P A r z y := by
  let f := fun t => kernel c p P A r t y
  let g := fun t => kernel c p (P ∪ Z) A r t y
  have b : Grounded c p (P ∪ Z) := h.enlarge subset_union_left
  suffices f-g = ∑ z ∈ Z, f z • (fun t => landed c p (P ∪ Z) A r t z) by
    simpa only [f,g,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      mul_comm,dropAt] using congrFun this x
  apply injective b a A
  rw [map_sub,map_sum]
  simp only [map_smul,landed_eq b a]
  funext t
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  by_cases w : t ∈ P ∪ Z
  · have k : g t = 0 := boundary b a A _ w
    simp only [mat,LinearMap.coe_mk,AddHom.coe_mk,w,↓reduceIte,k,sub_zero,ind,mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq]
    by_cases n : t ∈ Z
    · simp [n]
    have d : f t = 0 := boundary h a A _ ((mem_union.mp w).resolve_right n)
    simp [d,n]
  have v : t ∉ P := fun s => w (mem_union_left _ s)
  simp only [mat,LinearMap.coe_mk,AddHom.coe_mk,w,↓reduceIte,mul_zero,sum_const_zero]
  exact sub_eq_zero.mpr ((poisson h a A y v).trans (poisson b a A y w).symm)

theorem kernel_mono (A : Finset S) (b : P ⊆ Q) (x y : S) :
    kernel c p Q A r x y ≤ kernel c p P A r x y := by
  have z := factor_drop h a A Q x y
  rw [dropAt,union_eq_right.mpr b] at z
  rw [← sub_nonneg,z]
  exact sum_nonneg fun t _ => mul_nonneg (landed_nonneg (h.enlarge b) a A x t)
    (nonneg h a A t y)

theorem drop_bound (A : Finset S) {M : ℝ} (m : 0 ≤ M) (x : S)
    (f : ∀ z ∈ Z, kernel c p P A r z y ≤ M) :
    dropAt c p P A Z r x y ≤ M := by
  have b : Grounded c p (P ∪ Z) := h.enlarge subset_union_left
  rw [factor_drop h a]
  refine (sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (f _ hz)
    (landed_nonneg b a _ x z))).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left m (landed_mass b a A Z x)

end Damped

end Current

end PD3
