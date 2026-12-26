module

public import PD3.GreenEntry

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

/-- Inversion on functions vanishing on the boundary. No symmetry of
the one-step operator is used. -/
theorem entry_solution (h : Grounded c p P) {u : S → ℝ}
    (b : ∀ z ∈ P, u z = 0) (y : S) :
    ∑ x, (u x - transition c p u x) * entry c p P y x = u y := by
  let f := fun x => u x - transition c p u x
  suffices (∑ x, f x • green c p P (fun t => ind (t = x))) = u by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,entry] using congrFun this y
  apply h.injective
  simp only [map_sum,map_smul,green_eq h]
  funext z
  by_cases a : z ∈ P
  · simp [operator,a,b z a]
  simp [operator,a,f,ind]

/-- Both orders of multiplication by K give the same diagonal. -/
def diagonal (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (z : S) :=
  entry c p P z z - ind (z ∉ P)

theorem diag_in (h : Grounded c p P) (x : S) :
    (joint p).E (fun w => entry c p P (c.perm w x) x) = diagonal c p P x := by
  by_cases a : x ∈ P
  · simp [diagonal,entry_pin h a,a]
  have e := green_interior h (fun z => ind (z = x)) a
  rw [ind_true rfl] at e
  unfold diagonal entry
  rw [ind_true a]
  exact (eq_sub_iff_add_eq.mpr (add_comm _ _ |>.trans (sub_eq_iff_eq_add.mp e).symm))

theorem diag_out (h : Grounded c p P) (y : S) :
    (joint p).E (fun w => entry c p P y ((c.perm w).symm y)) = diagonal c p P y := by
  by_cases a : y ∈ P
  · simp [diagonal,entry,green_zero h _ a,a]
  have e := entry_solution h (u := fun z => ind (z = y)) (by
    intro z hz
    exact ind_false (fun q => a (q ▸ hz))) y
  have k (w) :
      (∑ x, ind (c.perm w x = y) * entry c p P y x) =
        entry c p P y ((c.perm w).symm y) := by
    simp [ind,← Equiv.eq_symm_apply]
  simp only [sub_mul,sum_sub_distrib,transition,← Law.mul_const] at e
  rw [← Law.sum (joint p) _ (fun x w => ind (c.perm w x = y) * entry c p P y x)] at e
  simp only [k] at e
  have m : (∑ x, ind (x = y) * entry c p P y x) = entry c p P y y := by simp [ind]
  rw [m,ind_true trivial] at e
  rw [diagonal,ind_true a]
  linarith


end Current

end PD3
