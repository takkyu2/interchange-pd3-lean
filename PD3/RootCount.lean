module

public import PD3.DisjointMerge

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Equiv Equiv.Perm Two
namespace Ewens

variable {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
  {f : J → I} {A B S : Finset I} {T U : Finset J} {x y : J} {π τ ρ : Perm J}

def labels (f : J → I) (π : Perm J) (x : J) :=
  (univ.filter fun y => Same π x y).image f

omit [DecidableEq J] in
theorem labels_mem (f : J → I) (π : Perm J) (x : J) : f x ∈ labels f π x :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,⟨0,rfl⟩⟩)

omit [DecidableEq J] in
theorem labels_sub (h : Fits f S π) (e : x ∈ pile f S) :
    labels f π x ⊆ S := by
  intro i u
  obtain ⟨y,a,rfl⟩ := mem_image.mp u
  exact pile_mem.mp (h.1.stable.orbit e (mem_filter.mp a).2)

omit [DecidableEq J] in
theorem pile_labels (h : Fits f S π) (e : x ∈ pile f S) (y : J) :
    y ∈ pile f (labels f π x) ↔ SameCycle π x y := by
  rw [pile_mem]
  constructor
  · intro a
    obtain ⟨z,b,u⟩ := mem_image.mp a
    have t := (mem_filter.mp b).2
    exact (connected.mp t).trans (connected.mp (h.2 _ (h.1.stable.orbit e t) _ u))
  intro a
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,connected.mpr a⟩)

omit [DecidableEq J] in
theorem one_labels (h : Fits f S π) (e : x ∈ pile f S) :
    One π (pile f (labels f π x)) := by
  constructor
  · intro y
    rw [pile_labels h e,pile_labels h e,sameCycle_apply_right]
  intro z a y b
  exact connected.mpr (((pile_labels h e z).mp a).symm.trans ((pile_labels h e y).mp b))

omit [DecidableEq J] in
theorem labels_eq (v : Surjective f) (h : One π (pile f A)) (e : x ∈ pile f A) :
    labels f π x = A := by
  ext i
  constructor
  · intro u
    obtain ⟨z,b,rfl⟩ := mem_image.mp u
    exact pile_mem.mp (h.1.orbit e (mem_filter.mp b).2)
  intro u
  obtain ⟨y,rfl⟩ := v i
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h.2 _ e y (pile_mem.mpr u)⟩)

theorem sum_mark (v : Surjective f) (h : Fits f S π) (e : x ∈ pile f S) :
    (∑ A ∈ S.powerset, if One π (pile f A) ∧ x ∈ pile f A then 1 else 0 : ℕ) = 1 := by
  rw [sum_eq_single (labels f π x)]
  · exact ite_eq_left ⟨one_labels h e,pile_mem.mpr (labels_mem ..)⟩
  · exact fun A _ n => ite_eq_right fun b => n (labels_eq v b.1 b.2).symm
  exact fun a => (a (mem_powerset.mpr (labels_sub h e))).elim

theorem count_mark (v : Surjective f) (h : Fits f S π) :
    (∑ A ∈ S.powerset, if One π (pile f A) then (pile f A).card else 0) =
      (pile f S).card := by
  calc
    _ = ∑ A ∈ S.powerset, ∑ x ∈ pile f S,
      if One π (pile f A) ∧ x ∈ pile f A then 1 else 0 := by
        refine sum_congr rfl fun A u => ?_
        by_cases a : One π (pile f A)
        · simp only [a,true_and,ite_true,sum_boole,Nat.cast_id]
          congr 1
          ext x
          rw [mem_filter,and_iff_right_of_imp (fun b => pile_sub f (mem_powerset.mp u) b)]
        simp [a]
    _ = _ := by
      rw [sum_comm,sum_congr rfl fun x e => sum_mark v h e]
      simp

/-- Double-count the choice of a marked sample. Its orbit is a union of
complete blocks, including when the blocks are singletons. -/
theorem recurrence (v : Surjective f) (S : Finset I) :
    (pile f S).card * (choices f S).card =
      ∑ A ∈ S.powerset,
        ((pile f A).card * (full (pile f A)).card) * (choices f (S \ A)).card := by
  calc
    _ = ∑ _π ∈ choices f S, (pile f S).card := by simp [mul_comm]
    _ = ∑ π ∈ choices f S, ∑ A ∈ S.powerset,
        if One π (pile f A) then (pile f A).card else 0 :=
      sum_congr rfl fun _ e => (count_mark v (choices_mem.mp e)).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun A a => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm _ (pile f A).card,
        mul_assoc (pile f A).card,← count_split f (mem_powerset.mp a)]
      rfl

end Ewens

end PD3
