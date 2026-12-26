module

public import PD3.SampleOrder

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {x : I → X} {σ : Equiv.Perm I} {i j : I} {r k l : ℕ}
variable {g : X → X → ℝ} {B D : ℝ}

def flow (π : Equiv.Perm X) (g : X → X → ℝ) (z : X) := g z (π z)

def outgoing (π : Equiv.Perm X) (x : I → X) (g : X → X → ℝ) (i : I) :=
  reward π (pins x) (flow π g) (x i)

/-- Charge recorded at the receiving label. This convention is essential
when the outgoing tips at two source labels are exchanged. -/
def receipt (π : Equiv.Perm X) (x : I → X) (g : X → X → ℝ) (i : I) :=
  outgoing π x g ((order π x).symm i)

def BoundedSums (π : Equiv.Perm X) (r : ℕ) (g : X → X → ℝ) (D : ℝ) :=
  ∀ z t, t ≤ r → Long π z (t-1) → |paid π (flow π g) z t| ≤ D

omit [Fintype X] in
theorem front_pay {a b : X} {P : Finset X} (c : Cut π τ P a b k l)
    (g : X → X → ℝ) :
    paid τ (flow τ g) a k = paid π (flow π g) a k := by
  refine sum_congr rfl fun m hm => ?_
  have d := mem_range.mp hm
  rw [flow,flow,← iterate_succ_apply' τ,c.front (show m+1 ≤ k from d),c.front d.le,
    iterate_succ_apply']

omit [DecidableEq I] in
theorem move_source (c : Cut π τ (pins x) (x i) (x j) k l)
    (u : k < r) (v : l < r) (b : ∀ y z, |g y z| ≤ B) (h : BoundedSums π r g D) :
    |outgoing τ x g i - outgoing π x g j| ≤ 2*D + B := by
  have p : Long π (x i) (k-1) := fun a e =>
    initial_long c.ha a (lt_of_lt_of_le e ((Nat.sub_le ..).trans c.ia))
  have q : Long π (x j) (l+1-1) := fun a e =>
    initial_long c.hb a (lt_of_lt_of_le e (by simpa using c.jb))
  have z := h _ _ u.le p
  have t := h _ _ v q
  unfold outgoing
  rw [c.difference (fun y ha hb => by simp [flow,c.flip.rest y ha hb])]
  have e : paid τ (flow τ g) (x i) (k+1) =
      paid π (flow π g) (x i) k + flow τ g (τ^[k] (x i)) := by
    rw [← front_pay c,paid,paid,sum_range_succ]
  rw [e]
  refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  exact (add_le_add (add_le_add z (b ..)) t).trans_eq (by ring)

theorem move_receipt (d : Injective x) (c : Cut π τ (pins x) (x i) (x j) k l)
    (u : k < r) (v : l < r) (b : ∀ y z, |g y z| ≤ B) (h : BoundedSums π r g D)
    (bp : 0 ≤ B) (dp : 0 ≤ D) (a : I) :
    |receipt τ x g a - receipt π x g a| ≤ 2*D + B := by
  have e : (order π x).symm a = Equiv.swap i j ((order τ x).symm a) := by
    apply (order π x).injective
    rw [Equiv.apply_symm_apply,← Equiv.Perm.mul_apply,← rewire d c,Equiv.apply_symm_apply]
  unfold receipt
  rw [e]
  generalize (order τ x).symm a = m
  by_cases t : m = i
  · rw [t,Equiv.swap_apply_left]
    exact move_source c u v b h
  by_cases y : m = j
  · rw [y,Equiv.swap_apply_right]
    exact move_source c.comm v u b h
  rw [Equiv.swap_apply_of_ne_of_ne t y,outgoing,outgoing,c.reward_rest (g := flow π g)
    (pinned x m) (d.ne t) (d.ne y) (fun w ha hb => by simp [flow,c.flip.rest w ha hb]),
    sub_self,abs_zero]
  positivity

abbrev Payoff (I : Type) :=
  Finset I → Equiv.Perm I → (I → ℝ) → (I → ℝ) → ℝ

def BoundedTest (f : Payoff I) (L : ℝ) :=
  ∀ (S : Finset I) (ρ : Equiv.Perm I) (a b : I → ℝ), |f S ρ a b| ≤ L

def Regular (f : Payoff I) (H : ℝ) :=
  ∀ (S : Finset I) (ρ : Equiv.Perm I) (a b c d : I → ℝ) (u v : ℝ),
    0 ≤ u → 0 ≤ v → (∀ i, |a i-c i| ≤ u) → (∀ i, |b i-d i| ≤ v) →
      |f S ρ a b - f S ρ c d| ≤ H * (u+v)

def assess (x : I → X) (r : ℕ) (f : Payoff I) (g h : X → X → ℝ)
    (π : Equiv.Perm X) (ρ : Equiv.Perm I) :=
  f (roster π x r) ρ (receipt π x g) (receipt π x h)

theorem assess_changes {f : Payoff I} {H b : ℝ} {h : X → X → ℝ}
    {U V : Equiv.Perm X → ℝ}
    (hf : Regular f H) (bg : 0 ≤ B) (bh : 0 ≤ b)
    (hg : ∀ i j, |g i j| ≤ B) (hh : ∀ i j, |h i j| ≤ b)
    (ug : ∀ π, 0 ≤ U π) (vh : ∀ π, 0 ≤ V π)
    (u : ∀ π, BoundedSums π r g (U π)) (v : ∀ π, BoundedSums π r h (V π)) (x : I → X) :
    Changes x r (assess x r f g h) (fun π => H * (2*U π+B+(2*V π+b))) := by
  intro π e i j d a y τ k l p q c ρ
  have z := (stable_roster e).1.1
  have o := (rewire_good e d a y p q c.flip).2.2.1
  rw [assess,assess,o]
  exact hf _ _ _ _ _ _ _ _ (by have := ug π; positivity) (by have := vh π; positivity)
    (move_receipt z c p q hg (u π) bg (ug π)) (move_receipt z c p q hh (v π) bh (vh π))

end Marks

end PD3
