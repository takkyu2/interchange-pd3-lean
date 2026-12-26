module

public import PD3.PositiveCell

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

variable {g : S → S → ℝ}

omit [DecidableEq S] [Fintype G] in
theorem flip_balance (a : Conserved c g) {v w : G → Bool} {x y : S}
    (f : Flip (c.perm v) (c.perm w) x y) (e : x ≠ y) :
    row c g w x + row c g w y = row c g v x + row c g v y := by
  have r (z) (u : z ≠ x) (d : z ≠ y) : row c g v z = row c g w z :=
    congrArg (g z) (f.rest z u d).symm
  have m := flip_sum e (f := fun z => row c g v z - row c g w z)
    (fun z u d => sub_eq_zero.mpr (r z u d)) univ
  rw [sum_sub_distrib,a v w,sub_self,ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _)] at m
  linarith

omit [Fintype S] [DecidableEq S] in
theorem row_choice (c : Wiring S G) (z : S) (w : G → Bool) :
    c.perm w z = c.perm (fun _ => false) z ∨ c.perm w z = c.perm (fun _ => true) z := by
  cases a : c.query z with
  | none => exact Or.inl (output_eq c _ _ _ (by simp [a]))
  | some k =>
    cases b : w k
    · exact Or.inl (output_eq c _ _ _ (by intro i e; simp_all))
    exact Or.inr (output_eq c _ _ _ (by intro i e; simp_all))

omit [DecidableEq S] in
theorem partner (a : Conserved c g) (x : S)
    (b : c.perm (fun _ => true) x ≠ c.perm (fun _ => false) x) :
    ∃ y, c.perm (fun _ => true) x = c.perm (fun _ => false) y ∧
      row c g (fun _ => true) x + row c g (fun _ => true) y =
      row c g (fun _ => false) x + row c g (fun _ => false) y := by
  let v := fun _ : G => false
  let w := fun _ : G => true
  obtain ⟨k,hk⟩ : ∃ k, c.query x = some k := by
    cases e : c.query x with
    | none => exact (b (output_eq c x w v (by simp [e]))).elim
    | some k => exact ⟨k,rfl⟩
  let t := update v k true
  have d (z) (h : c.query z = some k) : c.perm w z = c.perm t z := by
    apply output_eq
    intro i e
    have := Option.some.inj (h.symm.trans e)
    simp [t,w,← this]
  have l : c.perm t x ≠ c.perm v x := by rw [← d x hk]; exact b
  obtain ⟨y,n,f⟩ : ∃ y, x ≠ y ∧ Flip (c.perm v) (c.perm t) x y := by
    rcases single_update c v k true with e|⟨j,y,n,f⟩
    · exact (l (congrArg (fun σ : Equiv.Perm S => σ x) e.symm)).elim
    by_cases q : x = j
    · subst j; exact ⟨y,n,f⟩
    by_cases r : x = y
    · subst y; exact ⟨j,n.symm,f.comm⟩
    exact (l (f.rest _ q r)).elim
  have q : c.query y = some k := by
    by_contra e
    exact n ((c.perm v).injective (f.right.symm.trans (c.local_change v k true y e)))
  refine ⟨y,(d _ hk).trans f.left,?_⟩
  have u := flip_balance a f n
  change row c g w x + row c g w y = _
  unfold row at u ⊢
  rw [d _ hk,d _ q]
  exact u



omit [DecidableEq S] in
/-- Conservation on a two-port gate permits separating the weight into
an input cost and an output cost. This holds even on zero-mass settings. -/
theorem Conserved.separate (a : Conserved c g) :
    ∃ A B : S → ℝ, ∀ w x, row c g w x = A x + B (c.perm w x) := by
  let v := fun _ : G => false
  let u := fun _ : G => true
  let A := fun x => (row c g v x + row c g u x)/2
  let B := fun y => row c g v ((c.perm v).symm y) - A ((c.perm v).symm y)
  refine ⟨A,B,fun w x => ?_⟩
  have b (y : S) : B (c.perm v y) = row c g v y - A y := by simp [B]
  by_cases d : c.perm w x = c.perm v x
  · have e : row c g w x = row c g v x := congrArg (g x) d
    rw [e,d,b]
    ring
  have q : c.perm w x = c.perm u x := (row_choice c x w).resolve_left d
  obtain ⟨y,l,m⟩ := partner a x (fun k => d (q.trans k))
  have e : row c g w x = row c g u x := congrArg (g x) q
  change c.perm u x = c.perm v y at l
  change row c g u x + row c g u y = row c g v x + row c g v y at m
  rw [e,q,l,b]
  unfold A
  linarith


end Current

end PD3
