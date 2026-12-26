module

public import PD3.ResolEntropy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
open Damped
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

variable (h : Grounded c p P) (m : 0 ≤ r)
include h m

theorem row_mass (A : Finset S) (x : S) : r * ∑ z ∈ A, kernel c p P A r x z ≤ 1 := by
  let u := fun x => ind (x ∉ P)
  have b : ∀ x ∈ P, u x = 0 := fun x t => ind_false (not_not.mpr t)
  have l (y) : 0 ≤ kernel c p P A r x y * (u y-transition c p u y) := by
    by_cases w : y ∈ P
    · rw [opposite h m A x w,zero_mul]
    apply mul_nonneg (nonneg h m A _ _)
    rw [sub_nonneg,show u y = 1 from ind_true w]
    exact ((joint p).mono (g := fun _ => 1) fun _ => (ind_mem _).2).trans_eq (Law.const ..)
  have e := adjoint_pair h m A x u b
  have k (y) : kernel c p P A r x y * u y = kernel c p P A r x y := by
    by_cases t : y ∈ P
    · simp [opposite h m A x t]
    rw [show u y = 1 from ind_true t,mul_one]
  simp only [k] at e
  exact (le_add_of_nonneg_left (sum_nonneg fun y _ => l y)).trans (e.le.trans (ind_mem _).2)

theorem col_mass (A : Finset S) (x : S) : r * ∑ z ∈ A, kernel c p P A r z x ≤ 1 := by
  let f := fun y => kernel c p P A r y x
  let u := fun y => ind (y ∉ P)
  have b : ∀ y ∈ P, u y = 0 := fun y t => ind_false (not_not.mpr t)
  have l (y) : f y - transition c p f y ≤ u y * (f y-transition c p f y) := by
    by_cases w : y ∈ P
    · have k : f y = 0 := boundary h m A x w
      rw [b y w,zero_mul,k,zero_sub,neg_nonpos]
      exact (joint p).nonneg_E fun _ => nonneg h m A _ _
    rw [show u y = 1 from ind_true w,one_mul]
  have a := sum_le_sum (s := univ) fun y _ => l y
  rw [sum_sub_distrib,doubly,sub_self] at a
  have e := dirichlet_pair h m A x u b
  have k (y) : u y * kernel c p P A r y x = kernel c p P A r y x := by
    by_cases t : y ∈ P
    · simp [boundary h m A x t]
    rw [show u y = 1 from ind_true t,one_mul]
  simp only [k] at e
  exact (le_add_of_nonneg_left a).trans (e.le.trans (ind_mem _).2)

theorem two_rates (A : Finset S) (d : 0 ≤ t) (x y : S) :
    kernel c p P A r x y - kernel c p P A t x y =
    (t-r)*∑ z ∈ A, kernel c p P A r x z * kernel c p P A t z y := by
  let f := fun z => kernel c p P A r x z
  let g := fun z => kernel c p P A t z y
  have k := adjoint_pair h m A x g (fun _ w => boundary h d A _ w)
  have e (z) : f z * (g z - transition c p g z) =
      f z * ind (z = y) - (if z ∈ A then t*(f z*g z) else 0) := by
    by_cases l : z ∈ P
    · simp [f,opposite h m A x l]
    rw [← poisson h d A y l]
    unfold g
    split <;> ring
  change (∑ z, f z * (g z-transition c p g z)) + _ = _ at k
  simp only [e,sum_sub_distrib,sum_univ_filter,← mul_sum] at k
  rw [show (∑ z, f z * ind (z = y)) = f y by simp [ind]] at k
  unfold g f at k
  linarith

theorem kernel_le {B : Finset S} (d : r ≤ t) (e : A ⊆ B) (x y : S) :
    kernel c p P B t x y ≤ kernel c p P A r x y := by
  let f := fun z => kernel c p P A r x z
  let g := fun z => kernel c p P B t z y
  have z := m.trans d
  have k := adjoint_pair h m A x g (fun _ w => boundary h z B _ w)
  have u (i) : f i * (g i - transition c p g i) + (if i ∈ A then r*(f i*g i) else 0) ≤
      f i * ind (i = y) := by
    by_cases l : i ∈ P
    · simp [f,opposite h m A x l]
    have a : 0 ≤ f i := nonneg h m A _ _
    have b : 0 ≤ g i := nonneg h z B _ _
    rw [← poisson h z B y l, mul_add]
    refine add_le_add le_rfl ?_
    change _ ≤ f i * (if i ∈ B then t*g i else 0)
    by_cases y₀ : i ∈ A
    · rw [ite_eq_left y₀,ite_eq_left (e y₀),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d b) a
    rw [ite_eq_right y₀]
    split <;> positivity
  have v := sum_le_sum (s := univ) fun i _ => u i
  rw [sum_add_distrib,sum_univ_filter,← mul_sum,k] at v
  simpa [ind,f,g] using v

end Resol
end Current

end PD3
