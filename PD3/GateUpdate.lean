module

public import PD3.FlipCurrent
public import Toth34.Scheme

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
omit [Fintype S] [DecidableEq S] [Fintype G] in
theorem single_update (w : G → Bool) (i : G) (b : Bool) :
    c.perm w = c.perm (update w i b) ∨
    ∃ x y, x ≠ y ∧ Flip (c.perm w) (c.perm (update w i b)) x y := by
  let π := c.perm w
  let τ := c.perm (update w i b)
  have a (x : S) (h : τ x ≠ π x) : c.query x = some i :=
    of_not_not (fun e => h (c.local_change w i b x e))
  by_cases u : ∀ x, τ x = π x
  · exact Or.inl (Equiv.ext fun x => (u x).symm)
  push Not at u
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := π.surjective (τ x)
  have n : x ≠ y := by rintro rfl; exact hx hy.symm
  have m : τ y ≠ π y := fun e => n (τ.injective (hy.symm.trans e.symm))
  have r (z) (p : z ≠ x) (q : z ≠ y) : τ z = π z := by
    by_contra d
    exact (c.capacity i x y z (a _ hx) (a _ m) (a _ d) n).elim p q
  refine Or.inr ⟨x,y,n,hy.symm,?_,r⟩
  obtain ⟨z,hz⟩ := τ.surjective (π x)
  have p : z ≠ x := by rintro rfl; exact hx hz
  by_cases q : z = y
  · exact q ▸ hz
  exact (p (π.injective ((r z p q).symm.trans hz))).elim

def row (c : Wiring S G) (g : S → S → ℝ) (w : G → Bool) (z : S) := g z (c.perm w z)

def Conserved (c : Wiring S G) (g : S → S → ℝ) : Prop :=
  ∀ u v, (∑ z, row c g u z) = ∑ z, row c g v z

variable {c} {g : S → S → ℝ}

omit [Fintype G] in
theorem gate_cancel (h : Conserved c g) (P : Finset S) (w : G → Bool) (i : G) (b : Bool) :
    defect (c.perm w) P (row c g w) (row c g (update w i b)) +
    defect (c.perm (update w i b)) P (row c g (update w i b)) (row c g w) = 0 := by
  rcases single_update c w i b with a | ⟨x,y,n,a⟩
  · simp [row,a,defect,free,trapped]
  have r (z) (u : z ≠ x) (v : z ≠ y) : row c g w z = row c g (update w i b) z :=
    congrArg (g z) (a.rest z u v).symm
  refine flip_cancel P a n r ?_
  have d := flip_sum n (f := fun z => row c g w z-row c g (update w i b) z)
    (fun z u v => sub_eq_zero.mpr (r z u v)) univ
  rw [sum_sub_distrib,h w (update w i b),sub_self,ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _)] at d
  linarith

omit [DecidableEq S] [Fintype S] [Fintype G] in
theorem row_local (g : S → S → ℝ) (z : S) (i : G) (a : c.query z ≠ some i) :
    Ignores i (fun w => row c g w z) :=
  fun w b => congrArg (g z) (c.local_change w i b z a)

theorem swap_zero (i : G) (D : (G → Bool) → (G → Bool) → ℝ)
    (h : ∀ w b, D w (update w i b) + D (update w i b) w = 0) :
    (joint p).E (fun w => (p i).E (fun b => D w (update w i b))) = 0 := by
  rw [← joint_refresh p i,← (joint p).const 0]
  refine (joint p).congr fun w => ?_
  let f := fun t b => D (update w i t) (update w i b)
  have e (t b) : f t b = - f b t := by
    apply eq_neg_of_add_eq_zero_left
    simpa [f] using h (update w i t) b
  have u := (p i).swap (p i) f
  have r : (p i).E (fun b => (p i).E (fun t => f t b)) =
      -(p i).E (fun b => (p i).E (fun t => f b t)) := by
    rw [← Law.neg]
    refine (p i).congr fun b => ?_
    rw [← Law.neg]
    exact (p i).congr fun t => e t b
  simp only [refresh,update_idem]
  change (p i).E (fun t => (p i).E (f t)) = 0
  change (p i).E (fun t => (p i).E (f t)) = _ at u
  exact eq_zero_of_neg_eq (u.trans r).symm

end Current

end PD3
