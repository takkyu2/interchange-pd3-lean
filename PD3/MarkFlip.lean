module

public import PD3.MarkSample

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}

variable {ε : ℝ} {μ : Law (Equiv.Perm X)}

def exactOrder (σ : Equiv.Perm I) (π : Equiv.Perm X) (x : I → X) (r : ℕ) :=
  Spaced π x r ∧ Next π x σ

def difference (σ : Equiv.Perm I) (i j : I) (x : I → X) (r : ℕ) (π : Equiv.Perm X) :=
  ind (exactOrder σ π x r) - ind (exactOrder (σ * Equiv.swap i j) π x r)

theorem test_swap (h : Pulse.Exchange μ r ε) (x : I → X) (σ : Equiv.Perm I) (d : i ≠ j) :
    |μ.E (difference σ i j x r)| ≤ μ.prob (fun π =>
      Spaced π x r ∧ ¬ Spaced π x (2*r)) + ε := by
  refine h (fun π => Spaced π x r) (x i) (x j) (fun _ e => e.pair d) _ ?_ ?_ ?_ _ ?_
  · intro π
    unfold difference
    rw [abs_le]
    constructor <;> linarith [ind_mem (exactOrder σ π x r),
      ind_mem (exactOrder (σ * Equiv.swap i j) π x r)]
  · intro π u
    simp [difference,exactOrder,u]
  · intro π τ k l a b p q e
    simp only [difference,exactOrder,p,q,true_and,cut_next p d a b e]
    rw [mul_assoc,show (Equiv.swap i j : Equiv.Perm I) * Equiv.swap i j = 1 by
      ext w; simp,mul_one,neg_sub]
  intro π t e τ k l a b f
  exact robust (by by_contra z; exact e ⟨t,z⟩) d a b f

theorem abs_mean {Y : Type} [Fintype Y] (ν : Law Y) {f g : Y → ℝ}
    (h : ∀ y, |f y| ≤ g y) : |ν.E f| ≤ ν.E g := by
  rw [abs_le,← ν.neg]
  exact ⟨ν.mono fun y => (abs_le.mp (h y)).1,ν.mono fun y => (abs_le.mp (h y)).2⟩

variable [Nonempty X]

def score (μ : Law (Equiv.Perm X)) (r : ℕ) (σ : Equiv.Perm I) :=
  (sample I μ).prob fun z => exactOrder σ z.1 z.2 r

omit [DecidableEq I] [Fintype X] [Nonempty X] in
theorem Spaced.mono (p : Spaced π x k) (h : r ≤ k) : Spaced π x r :=
  ⟨p.1,fun a => h.trans (p.2 a)⟩

theorem transpose (h : Pulse.Exchange μ r ε) (σ : Equiv.Perm I) (d : i ≠ j) :
    |score μ r σ - score μ r (σ * Equiv.swap i j)| ≤
      occupied I μ r - occupied I μ (2*r) + ε := by
  have p := abs_mean (batch I X) (fun y => test_swap h y σ d)
  have e (π : Equiv.Perm X) (x : I → X) :
      ind (Spaced π x r ∧ ¬ Spaced π x (2*r)) =
        ind (Spaced π x r) - ind (Spaced π x (2*r)) := by
    by_cases u : Spaced π x (2*r)
    · simp [u,u.mono (by omega : r ≤ 2*r)]
    simp [u]
  simp only [Law.prob,e,Law.add,Law.sub,Law.const] at p
  rw [Law.swap,Law.swap (batch I X),Law.swap (batch I X)] at p
  simp only [difference,Law.sub] at p
  simp only [score,occupied,Law.prob,sample,Law.pair_E]
  exact p

omit [Nonempty X] in
theorem select (π : Equiv.Perm X) (x : I → X) (r : ℕ) (P : Equiv.Perm I → Prop)
    (Q : Prop) (t : ∀ σ, Next π x σ → Injective x → (P σ ↔ Q)) :
    (∑ σ, ind (exactOrder σ π x r ∧ P σ)) = ind (Spaced π x r ∧ Q) := by
  by_cases a : Spaced π x r
  · obtain ⟨σ,c,h⟩ := has_next π a.1
    rw [sum_eq_single σ]
    · simp [exactOrder,a,c,t σ c a.1]
    · exact fun τ _ v => ind_false fun b => v (h τ b.1.2)
    simp
  simp [a,exactOrder]

theorem total_score (μ : Law (Equiv.Perm X)) (r : ℕ)
    (I : Type) [Fintype I] [DecidableEq I] :
    (∑ σ : Equiv.Perm I, score μ r σ) = occupied I μ r := by
  simp only [score,occupied,Law.prob]
  rw [← Law.sum (sample I μ) univ (fun σ z => ind (exactOrder σ z.1 z.2 r))]
  apply Law.congr
  intro z
  simpa only [and_true] using
    select z.1 z.2 r (fun _ => True) True (fun _ _ _ => Iff.rfl)

end Marks

end PD3
