module

public import PD3.RootCount
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Equiv Equiv.Perm Two
namespace Ewens

variable {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
  {f : J → I} {A B S : Finset I} {T U : Finset J} {x y : J} {π τ ρ : Perm J}

open Nat (factorial)

theorem pile_id (T : Finset J) : pile id T = T := by ext; simp

theorem choices_id (T : Finset J) :
    (choices id T).card = factorial T.card := by
  rw [← card_perms_of_finset]
  congr 1
  ext π
  rw [choices_mem,Fits,pile_id,mem_perms_of_finset_iff]
  constructor
  · exact fun w x h => by by_contra t; exact h (w.1 _ t)
  intro e
  refine ⟨fun x h => by by_contra u; exact h (e u),?_⟩
  intro x _ y u
  exact ⟨0,u⟩

def weight (T : Finset J) := T.card * (full T).card + (if T = ∅ then 1 else 0)

theorem with_empty (v : Surjective f) (S : Finset I) :
    (pile f S).card.succ * (choices f S).card =
      ∑ A ∈ S.powerset, weight (pile f A) * (choices f (S \ A)).card := by
  have e (A : Finset I) : pile f A = ∅ ↔ A = ∅ := by
    constructor
    · intro h
      apply eq_empty_of_forall_notMem
      intro a u
      obtain ⟨x,rfl⟩ := v a
      have p := pile_mem (f := f) |>.mpr u
      rw [h] at p
      exact notMem_empty _ p
    rintro rfl
    ext
    simp
  rw [Nat.succ_mul,recurrence v]
  simp only [weight,e,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul]
  simp

omit [Fintype J] in
theorem factorial_sum (T : Finset J) :
    ∑ A ∈ T.powerset, factorial A.card * factorial (T \ A).card =
      factorial T.card.succ := by
  calc
    _ = ∑ A ∈ T.powerset, factorial A.card * factorial (T.card-A.card) :=
      sum_congr rfl fun _ h => by rw [card_sdiff_of_subset (mem_powerset.mp h)]
    _ = ∑ _k ∈ range (T.card+1), factorial T.card := by
      rw [sum_powerset_apply_card (fun k => factorial k * factorial (T.card-k))]
      refine sum_congr rfl fun k h => ?_
      rw [smul_eq_mul,← mul_assoc,Nat.choose_mul_factorial_mul_factorial
        (Nat.le_of_lt_succ (mem_range.mp h))]
    _ = _ := by simp [Nat.factorial_succ]

theorem weight_eq (T : Finset J) : weight T = factorial T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have e := with_empty (f := id) surjective_id T
    simp only [pile_id,choices_id] at e
    rw [← Nat.factorial_succ,← factorial_sum] at e
    rw [← add_sum_erase _ _ (mem_powerset_self T),← add_sum_erase _ (fun A =>
      weight A * factorial (T \ A).card) (mem_powerset_self T)] at e
    have r : (∑ A ∈ T.powerset.erase T, weight A * factorial (T \ A).card) =
        ∑ A ∈ T.powerset.erase T, factorial A.card * factorial (T \ A).card := by
      refine sum_congr rfl fun A h => ?_
      obtain ⟨n,u⟩ := mem_erase.mp h
      rw [ih A (ssubset_of_subset_of_ne (mem_powerset.mp u) n)]
    rw [r] at e
    simpa using (Nat.add_right_cancel e).symm

theorem count_eq (v : Surjective f) (S : Finset I) :
    (pile f S).card.succ * (choices f S).card =
      ∑ A ∈ S.powerset, factorial (pile f A).card * (choices f (S \ A)).card := by
  simpa only [weight_eq] using with_empty v S

end Ewens

end PD3
