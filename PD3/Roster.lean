module

public import PD3.MarkFlip

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}

/-- Labels with sufficiently long *outgoing* gaps. -/
def roster (π : Equiv.Perm X) (x : I → X) (r : ℕ) :=
  univ.filter fun i => r ≤ lag π (pins x) (x i)

def order (π : Equiv.Perm X) (x : I → X) : Equiv.Perm I :=
  if h : Injective x then (has_next π h).choose else 1

def Clean (π : Equiv.Perm X) (x : I → X) (r : ℕ) :=
  Injective x ∧ ∀ i ∉ roster π x r, order π x i = i

/-- The sampling error involves only collisions of two labels and a thin band
of return times. It does not exclude the mass of the short cycles. -/
def defect (π : Equiv.Perm X) (x : I → X) (r : ℕ) :=
  (∃ i j, i ≠ j ∧ Near π (2*r) (x i) (x j)) ∨
  ∃ i, Long π (x i) r ∧ ¬Long π (x i) (2*r)

omit [DecidableEq I] [Fintype X] in
@[simp] theorem mem_roster : i ∈ roster π x r ↔ r ≤ lag π (pins x) (x i) := by
  simp [roster]

omit [DecidableEq I] in
theorem order_next (π : Equiv.Perm X) (h : Injective x) :
    Next π x (order π x) := by
  rw [order,dite_eq_left h]; exact (has_next π h).choose_spec.1

omit [DecidableEq I] [Fintype X] in
theorem long_label (h : i ∈ roster π x r) : Long π (x i) r :=
  fun _ e => initial_long (pinned x i) _ (e.trans_le (mem_roster.mp h))

omit [DecidableEq I] in
theorem stable_roster (e : ¬defect π x r) :
    Clean π x r ∧ ∀ i, i ∈ roster π x r ↔ Long π (x i) r ∧ i ∈ roster π x (2*r) := by
  obtain ⟨f,g⟩ := not_or.mp e
  have inj : Injective x := fun i j h => by
    by_contra d
    exact f ⟨i,j,d,0,Nat.zero_le _,h⟩
  have tip (i) (u : i ∉ roster π x (2*r)) : order π x i = i := by
    by_contra n
    exact f ⟨i,order π x i,Ne.symm n,lag π (pins x) (x i)+1,
      lt_of_not_ge (mt mem_roster.mpr u),order_next π inj i⟩
  refine ⟨⟨inj,fun i v => tip i fun z => v (mem_roster.mpr
    (le_trans (by omega) (mem_roster.mp z)))⟩,fun i => ⟨fun u => ⟨long_label u,?_⟩,
      fun p => mem_roster.mpr (le_trans (by omega) (mem_roster.mp p.2))⟩⟩
  by_contra b
  exact g ⟨i,long_label u,fun z => z _ (lt_of_not_ge (mt mem_roster.mpr b))
    ((order_next π inj i).trans (congrArg x (tip i b)))⟩

omit [DecidableEq I] [Fintype X] in
theorem label_pair (p : Injective x) (d : i ≠ j)
    (u : i ∈ roster π x r) (v : j ∈ roster π x r) :
    Ready π r (x i) (x j) := by
  refine ⟨long_label u,long_label v,?_,?_⟩
  · rintro ⟨k,a,h⟩
    exact no_cross (pinned x i) (pinned x j) (p.ne d) (a.trans (mem_roster.mp u))
      (Nat.zero_le _) h
  rintro ⟨k,a,h⟩
  exact no_cross (pinned x j) (pinned x i) (p.ne d.symm) (a.trans (mem_roster.mp v))
    (Nat.zero_le _) h

theorem rewire (p : Injective x)
    (c : Cut π τ (pins x) (x i) (x j) k l) :
    order τ x = order π x * Equiv.swap i j := by
  apply Equiv.ext
  intro a
  apply p
  rw [← order_next τ p,c.successor (pinned x a),Equiv.Perm.mul_apply,← order_next π p]
  by_cases y : a = i
  · simp [y]
  by_cases z : a = j
  · simp [z]
  rw [Equiv.swap_apply_of_ne_of_ne y z,Equiv.swap_apply_of_ne_of_ne (p.ne y) (p.ne z)]

theorem rewire_good (e : ¬defect π x r) (d : i ≠ j)
    (u : i ∈ roster π x r) (v : j ∈ roster π x r)
    (a : k < r) (b : l < r) (z : Flip π τ (π^[k] (x i)) (π^[l] (x j))) :
    Cut π τ (pins x) (x i) (x j) k l ∧ order τ x = order π x * Equiv.swap i j ∧
      roster τ x r = roster π x r ∧ Clean τ x r := by
  obtain ⟨⟨p,o⟩,w⟩ := stable_roster e
  have h := mem_roster.mp (((w i).mp u).2)
  have t := mem_roster.mp (((w j).mp v).2)
  have c : Cut π τ (pins x) (x i) (x j) k l :=
    ⟨pinned ..,pinned ..,p.ne d,by omega,by omega,z⟩
  have next := rewire p c
  have rr : roster τ x r = roster π x r := by
    ext m
    simp only [mem_roster]
    by_cases y : m = i
    · subst m; have := c.length_eq; omega
    by_cases q : m = j
    · subst m; have := c.comm.length_eq; omega
    rw [(c.unchanged (pinned x m) (p.ne y) (p.ne q)).1]
  refine ⟨c,next,rr,p,fun m q => ?_⟩
  rw [rr] at q
  rw [next,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
    (show m ≠ i from fun t => q (t ▸ u)) (show m ≠ j from fun t => q (t ▸ v)),o m q]

end Marks

end PD3
