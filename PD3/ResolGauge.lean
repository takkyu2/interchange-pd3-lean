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

def route (c : Wiring S G) (p : G → Law Bool) (P A : Finset S) (r : ℝ)
    (z : S) (f : S → S → ℝ) :=
  ∑ x, kernel c p P A r z x * (joint p).E fun w =>
    f x (c.perm w x) * kernel c p P A r (c.perm w x) z

def slope (c : Wiring S G) (p : G → Law Bool) (P A : Finset S) (r : ℝ)
    (f : S → S → ℝ) :=
  r * ∑ z ∈ A, route c p P A r z f

variable (h : Grounded c p P) (m : 0 ≤ r)
include h m

theorem balance (A : Finset S) (z : S) (u : S → ℝ) :
    let H := fun x => kernel c p P A r z x
    let F := fun x => kernel c p P A r x z
    (∑ x, H x * transition c p (fun y => u y * F y) x) =
      ∑ x, H x * (u x * transition c p F x) := by
  intro H F
  have e := adjoint_pair h m A z (fun y => u y * F y) (fun x b => by
    rw [show F x = 0 from boundary h m A z b,mul_zero])
  have l := dirichlet_pair h m A z (fun y => H y * u y) (fun x b => by
    rw [show H x = 0 from opposite h m A z b,zero_mul])
  dsimp only at e l
  simp only [mul_sub,sum_sub_distrib,mul_assoc] at e l
  simp only [H,F] at e l ⊢
  rw [mul_comm (kernel c p P A r z z) (u z)] at l
  linarith

theorem cancel (A : Finset S) (z : S) (u : S → ℝ) :
    route c p P A r z (fun x y => u y - u x) = 0 := by
  simp only [route,sub_mul,Law.sub,Law.const_mul,mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr (balance h m A z u)

theorem gauge (A : Finset S) (z : S) (u : S → ℝ) (f : S → S → ℝ) :
    route c p P A r z (fun x y => f x y - (u y - u x)) = route c p P A r z f := by
  have e := cancel h m A z u
  rw [← sub_zero (route c p P A r z f)]
  rw [← e]
  simp only [route,sub_mul,Law.sub,Law.const_mul,mul_sub,sum_sub_distrib]

end Resol
end Current

end PD3
