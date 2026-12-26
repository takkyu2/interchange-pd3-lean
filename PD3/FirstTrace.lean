module

public import PD3.GreenDiagonal
public import PD3.TwoPorts

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

variable {g : S → S → ℝ} {A B : S → ℝ}

def singleFlow (c : Wiring S G) (P : Finset S) (g : S → S → ℝ) (w : G → Bool) :=
  if Single (c.perm w) P then ∑ z ∈ dead (c.perm w) P, row c g w z else 0

/-- Trace of the Dirichlet inverse times the weighted transition.
Here K' has the row-transition convention, with the inverse vanishing
on the pins. -/
def traceFlow (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ) :=
  (joint p).E fun w => ∑ z, row c g w z * entry c p P (c.perm w z) z

omit [DecidableEq S] [Fintype G] in
theorem single_split (f : ∀ w x, row c g w x = A x + B (c.perm w x)) (w : G → Bool) :
    singleFlow c P g w =
      ∑ z, (A z + B z) * ind (Single (c.perm w) P ∧ z ∈ dead (c.perm w) P) := by
  rw [singleFlow]
  by_cases b : Single (c.perm w) P
  · rw [ite_eq_left b]
    simp only [b,true_and,f,sum_add_distrib,(closed_dead _ _).sum B]
    rw [← sum_add_distrib]
    simp [ind,mul_ite,dead,sum_filter]
  simp [b]

theorem trace_split (h : Grounded c p P)
    (f : ∀ w x, row c g w x = A x + B (c.perm w x)) :
    traceFlow c p P g = ∑ x, (A x + B x) * diagonal c p P x := by
  have d (w) :
      (∑ z, row c g w z * entry c p P (c.perm w z) z) =
      (∑ z, A z * entry c p P (c.perm w z) z) +
      ∑ y, B y * entry c p P y ((c.perm w).symm y) := by
    rw [← Equiv.sum_comp (c.perm w) (fun y => B y * entry c p P y ((c.perm w).symm y))]
    simp [f,add_mul,sum_add_distrib]
  simp only [traceFlow,d,Law.add,Law.sum,Law.const_mul,diag_in h,diag_out h,add_mul,
    sum_add_distrib]

/-- The linear current identity follows by one-pin insertion, with
no expansion of determinants and no reversibility assumption. -/
theorem linear_identity (h : Grounded c p P) (a : Conserved c g) :
    (joint p).E (singleFlow c P g) = clearProb c p P * traceFlow c p P g := by
  obtain ⟨A,B,f⟩ := a.separate
  rw [trace_split h f,mul_sum,funext (single_split (P := P) f)]
  rw [Law.sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Law.const_mul]
  change _ * alone c p P z = _
  rw [alone_eq h,diagonal]
  ring


end Current

end PD3
