module

public import PD3.Toggle
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers
open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}

def pins (x : I → X) : Finset X := univ.image x

omit [DecidableEq I] [Fintype X] in
theorem pinned (x : I → X) (i : I) : x i ∈ pins x := mem_image_of_mem x (mem_univ _)

def Spaced (π : Equiv.Perm X) (x : I → X) (r : ℕ) :=
  Injective x ∧ ∀ i, r ≤ lag π (pins x) (x i)

def Next (π : Equiv.Perm X) (x : I → X) (σ : Equiv.Perm I) :=
  ∀ i, Current.tip π (pins x) (x i) = x (σ i)

omit [DecidableEq I] in
theorem has_next (π : Equiv.Perm X) (h : Injective x) : ∃! σ, Next π x σ := by
  have e (i : I) : ∃ j, Current.tip π (pins x) (x i) = x j := by
    obtain ⟨j,_,u⟩ := mem_image.mp (tip_pin (pin_live π (pinned x i)))
    exact ⟨j,u.symm⟩
  choose f b using e
  have p : Injective f := fun i j z =>
    h (tip_inj (pinned ..) (pinned ..) ((b i).trans ((congrArg x z).trans (b j).symm)))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp p)
  exact ⟨σ,b,fun τ t => Equiv.ext fun i => h ((t i).symm.trans (b i))⟩

omit [DecidableEq I] [Fintype X] in
theorem Spaced.long (h : Spaced π x r) (i : I) : Long π (x i) r :=
  fun _ e => initial_long (pinned x i) _ (e.trans_le (h.2 i))

omit [DecidableEq I] [Fintype X] in
theorem Spaced.pair (h : Spaced π x r) (e : i ≠ j) : Ready π r (x i) (x j) := by
  have d := h.1.ne e
  refine ⟨h.long i,h.long j,?_,?_⟩
  · rintro ⟨k,a,u⟩
    exact no_cross (pinned x i) (pinned x j) d (a.trans (h.2 i)) (Nat.zero_le _) u
  rintro ⟨k,a,u⟩
  exact no_cross (pinned x j) (pinned x i) d.symm (a.trans (h.2 j)) (Nat.zero_le _) u

omit [DecidableEq I] in
theorem spaced_of (l : ∀ i, Long π (x i) r)
    (g : ∀ i j, i ≠ j → ¬Near π r (x i) (x j)) :
    Spaced π x r := by
  refine ⟨fun i j e => by by_contra h; exact g i j h ⟨0,Nat.zero_le _,e⟩,fun i => ?_⟩
  by_contra! h
  obtain ⟨j,_,e⟩ := mem_image.mp (tip_pin (pin_live π (pinned x i)))
  by_cases u : i = j
  · subst j; exact l i _ h e.symm
  exact g i j u ⟨_,h,e.symm⟩

omit [DecidableEq I] [Fintype X] in
theorem Spaced.cut (h : Spaced π x r) (d : i ≠ j) (u : k < r) (v : l < r)
    (e : Flip π τ (π^[k] (x i)) (π^[l] (x j))) :
    Cut π τ (pins x) (x i) (x j) k l :=
  ⟨pinned ..,pinned ..,h.1.ne d,u.le.trans (h.2 i),v.le.trans (h.2 j),e⟩

omit [DecidableEq I] in
theorem robust (h : Spaced π x (2*r)) (d : i ≠ j) (u : k < r) (v : l < r)
    (e : Flip π τ (π^[k] (x i)) (π^[l] (x j))) : Spaced τ x r := by
  have c := h.cut d (by omega) (by omega) e
  refine ⟨h.1,fun a => ?_⟩
  by_cases p : a = i
  · subst a; have := c.length_eq; have := h.2 j; omega
  by_cases q : a = j
  · subst a; have := c.comm.length_eq; have := h.2 i; omega
  rw [(c.unchanged (pinned x a) (h.1.ne p) (h.1.ne q)).1]
  have := h.2 a; omega

theorem cut_next (h : Spaced π x r) (d : i ≠ j) (u : k < r) (v : l < r)
    (e : Flip π τ (π^[k] (x i)) (π^[l] (x j))) (σ : Equiv.Perm I) :
    Next τ x σ ↔ Next π x (σ * Equiv.swap i j) := by
  have c := h.cut d u v e
  have t (a : I) : Current.tip τ (pins x) (x a) =
      Current.tip π (pins x) (x (Equiv.swap i j a)) := by
    rw [c.successor (pinned x a)]
    congr 1
    by_cases p : a = i
    · simp [p]
    by_cases q : a = j
    · simp [q]
    rw [Equiv.swap_apply_of_ne_of_ne p q,Equiv.swap_apply_of_ne_of_ne (h.1.ne p) (h.1.ne q)]
  constructor
  · intro w a
    simpa [t] using w (Equiv.swap i j a)
  intro w a
  rw [t,w]
  simp

omit [DecidableEq I] [Fintype X] in
theorem Next.reach (e : Next π x σ) (h : Injective x) (i j : I) :
    Same π (x i) (x j) ↔ Same σ i j := by
  constructor
  · rintro ⟨k,u⟩
    induction k using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      cases k with
      | zero => exact ⟨0,h u⟩
      | succ k =>
        have a : lag π (pins x) (x i) ≤ k :=
          lag_le (by rw [← iterate_succ_apply,u]; exact pinned ..)
        obtain ⟨m,g⟩ := ih (k-lag π (pins x) (x i)) (by omega) (σ i) (by
          rw [← e,Current.tip,← iterate_succ_apply,← iterate_add_apply,
            show k-lag π (pins x) (x i)+(lag π (pins x) (x i)+1) = k+1 by omega,u])
        exact ⟨m+1,by rw [iterate_succ_apply,g]⟩
  rintro ⟨k,rfl⟩
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨m,g⟩ := ih
    refine ⟨lag π (pins x) (x (σ^[k] i))+1+m,?_⟩
    rw [iterate_add_apply,g,iterate_succ_apply' σ]
    exact e _

end Marks

end PD3
