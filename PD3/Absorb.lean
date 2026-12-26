module

public import PD3.SignedCross

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

variable {g : S → S → ℝ} {J : Finset S → (G → Bool) → ℝ}

def deadSquares (c : Wiring S G) (P : Finset S) (g : S → S → ℝ) (w : G → Bool) :=
  ∑ C ∈ internal (c.perm w) P, totalFlow c g C w ^ 2

def omittedCross (c : Wiring S G) (P : Finset S) (J : Finset S → (G → Bool) → ℝ)
    (g : S → S → ℝ) (w : G → Bool) :=
  let D := dead (c.perm w) P
  ∑ C ∈ internal (c.perm w) P, (1 - J (D \ C) w) *
    (deadFlow c P g w - totalFlow c g C w) * totalFlow c g C w

omit [Fintype G] in
theorem restore_cross (c : Wiring S G) (P : Finset S) (J : Finset S → (G → Bool) → ℝ)
    (g : S → S → ℝ) (w : G → Bool) :
    (∑ C ∈ internal (c.perm w) P,
      J (dead (c.perm w) P \ C) w * (deadFlow c P g w - totalFlow c g C w) * totalFlow c g C w) =
      deadFlow c P g w ^ 2 - deadSquares c P g w - omittedCross c P J g w := by
  have e : (∑ C ∈ internal (c.perm w) P, totalFlow c g C w) = deadFlow c P g w :=
    internal_sum _ _ _
  rw [sq]
  unfold deadSquares omittedCross
  rw [← e,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  simp only [e]
  exact sum_congr rfl fun C _ => by ring

theorem signed_identity (a : Conserved c g) (e : ∀ U, within (exposed c U) (J U))
    (ok : ∀ U w, Published (c.perm w) P U → J U w ≠ 0 →
      Grounded (freeze c (exposed c U) w) p (P ∪ U)) :
    (joint p).E (fun w => deadFlow c P g w ^ 2) - (joint p).E (deadSquares c P g) -
      (joint p).E (omittedCross c P J g) =
    (joint p).E (fun w => J (dead (c.perm w) P) w * deadFlow c P g w *
      residualTrace c p P g (dead (c.perm w) P) w) := by
  rw [cross_identity a e ok,← Law.sub,← Law.sub]
  exact (joint p).congr fun w => (restore_cross _ _ _ _ w).symm

theorem signed_bound (a : Conserved c g) (e : ∀ U, within (exposed c U) (J U))
    (ok : ∀ U w, Published (c.perm w) P U → J U w ≠ 0 →
      Grounded (freeze c (exposed c U) w) p (P ∪ U))
    (l : (G → Bool) → ℝ) (b : ∀ w, 0 ≤ l w) :
    (joint p).E (fun w => deadFlow c P g w ^ 2) ≤
    2 * (joint p).E (deadSquares c P g) + 2 * (joint p).E (omittedCross c P J g) +
      (joint p).E (fun w => (refFlow c p P J g w + l w * deadFlow c P g w)^2) := by
  have h := signed_identity a e ok
  have q : 2 * (joint p).E (fun w => J (dead (c.perm w) P) w * deadFlow c P g w *
      residualTrace c p P g (dead (c.perm w) P) w) ≤
      (joint p).E (fun w => deadFlow c P g w ^ 2) +
      (joint p).E (fun w => (refFlow c p P J g w + l w * deadFlow c P g w)^2) := by
    rw [← Law.const_mul,← Law.add]
    apply (joint p).mono
    intro w
    have k := sq_nonneg (refFlow c p P J g w + l w * deadFlow c P g w - deadFlow c P g w)
    unfold refFlow at k ⊢
    nlinarith [mul_nonneg (b w) (sq_nonneg (deadFlow c P g w))]
  linarith



/-- Add back a multiple of the signed current already exposed, per
input wire. In applications the weights are normalized volume marks. -/
def compensate (c : Wiring S G) (g : S → S → ℝ)
    (A : Finset S → (G → Bool) → S → ℝ) (U : Finset S) (w : G → Bool) (x y : S) :=
  g x y + A U w x * totalFlow c g U w

variable {A : Finset S → (G → Bool) → S → ℝ}

omit [DecidableEq S] [Fintype S] in
theorem held_compensate (c : Wiring S G) (g : S → S → ℝ)
    (b : ∀ U, within (exposed c U) (A U)) (U : Finset S) :
    within (exposed c U) (compensate c g A U) := by
  intro w v
  funext x y
  rw [compensate,b U w v,held_flow c g U w v]
  rfl

theorem Conserved.compensate_mask (a : Conserved c g)
    (A : Finset S → (G → Bool) → S → ℝ) (U : Finset S) (w : G → Bool) :
    Conserved (freeze c (exposed c U) w) (mask U (compensate c g A U w)) := by
  apply Conserved.masked
  intro v t
  simp only [row,compensate,sum_add_distrib]
  exact congrArg (· + _) (a v t)

omit [Fintype G] in
theorem compensated_sum (c : Wiring S G) (g : S → S → ℝ) (w : G → Bool)
    (A : Finset S → (G → Bool) → S → ℝ) {C : Finset S} (h : C ∈ internal (c.perm w) P) :
    (∑ z ∈ C, compensate c g A (dead (c.perm w) P \ C) w z (c.perm w z)) =
      totalFlow c g C w +
      (∑ z ∈ C, A (dead (c.perm w) P \ C) w z) * (deadFlow c P g w - totalFlow c g C w) := by
  simp only [compensate,sum_add_distrib,← sum_mul,flow_split c g w h]
  rfl

def cutPrice (c : Wiring S G) (P : Finset S) (J : Finset S → (G → Bool) → ℝ)
    (g : S → S → ℝ) (w : G → Bool) :=
  ∑ C ∈ internal (c.perm w) P, (1 - J (dead (c.perm w) P \ C) w) * totalFlow c g C w ^ 2

def restoredWeight (c : Wiring S G) (P : Finset S) (J : Finset S → (G → Bool) → ℝ)
    (A : Finset S → (G → Bool) → S → ℝ) (w : G → Bool) :=
  ∑ C ∈ internal (c.perm w) P, J (dead (c.perm w) P \ C) w *
    (∑ z ∈ C, A (dead (c.perm w) P \ C) w z)^2

theorem square_fee {t r b x y : ℝ} (u : 0 ≤ t) (v : x^2 ≤ y) :
    x^2 ≤ 2 * (t * (x + r*(b - x))^2) + (1-t)*x^2 +
      4 * (t*r^2) * (b^2 + y) := by
  have g := mul_nonneg u (sq_nonneg (x+2*(r*(b-x))))
  have d := mul_nonneg (mul_nonneg u (sq_nonneg r)) (sq_nonneg (b+x))
  have e := mul_le_mul_of_nonneg_left v (mul_nonneg u (sq_nonneg r))
  linarith only [g,d,e]

omit [Fintype G] in
theorem square_budget (P : Finset S) (a : ∀ U w, 0 ≤ J U w)
    (A : Finset S → (G → Bool) → S → ℝ) (g : S → S → ℝ) (w : G → Bool) :
    deadSquares c P g w ≤ 2 * oneCost c P J (compensate c g A) w + cutPrice c P J g w +
      4 * restoredWeight c P J A w * (deadFlow c P g w ^ 2 + deadSquares c P g w) := by
  unfold oneCost cutPrice restoredWeight
  rw [mul_sum,← sum_add_distrib,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun C h => ?_
  rw [compensated_sum c g w A h]
  exact square_fee (a _ _) (single_le_sum (f := fun U => totalFlow c g U w ^ 2)
    (fun _ _ => sq_nonneg _) h)



def badWeight (c : Wiring S G) (P : Finset S) (J : Finset S → (G → Bool) → ℝ)
    (g : S → S → ℝ) (A : Finset S → (G → Bool) → S → ℝ) (w : G → Bool) :=
  max (4 * restoredWeight c P J A w - 1/16) 0 *
    (deadFlow c P g w ^ 2 + deadSquares c P g w)

omit [Fintype G] in
theorem square_loss (P : Finset S) (a : ∀ U w, 0 ≤ J U w)
    (A : Finset S → (G → Bool) → S → ℝ) (g : S → S → ℝ) (w : G → Bool) :
    deadSquares c P g w ≤ 2 * oneCost c P J (compensate c g A) w + cutPrice c P J g w +
      badWeight c P J g A w + 1/16 * (deadFlow c P g w ^ 2 + deadSquares c P g w) := by
  have m : 0 ≤ deadSquares c P g w := sum_nonneg fun _ _ => sq_nonneg _
  have d := mul_le_mul_of_nonneg_right (le_max_left (4 * restoredWeight c P J A w - 1/16) 0)
    (add_nonneg (sq_nonneg (deadFlow c P g w)) m)
  unfold badWeight
  linarith only [d,square_budget (c := c) P a A g w]

/-- Simultaneous finite bound for the signed sum, all individual
squares, and all compensated live arcs. The last three errors only
involve actual currents and the selected weights, never inverse norms
on configurations excluded by the test. -/
theorem absorb (a : Conserved c g) (e : ∀ U, within (exposed c U) (J U))
    (q : ∀ U w, 0 ≤ J U w) (f : ∀ U, within (exposed c U) (A U))
    (ok : ∀ U w, Published (c.perm w) P U → J U w ≠ 0 →
      Grounded (freeze c (exposed c U) w) p (P ∪ U))
    (l : (G → Bool) → ℝ) (b : ∀ w, 0 ≤ l w) :
    13/16 * ((joint p).E (fun w => deadFlow c P g w ^ 2) + (joint p).E (deadSquares c P g)) +
      3 * (joint p).E (liveCost c P J (compensate c g A)) ≤
    3 * (joint p).E (reference c p P J (compensate c g A)) +
      (joint p).E (fun w => (refFlow c p P J g w + l w * deadFlow c P g w)^2) +
      2 * (joint p).E (omittedCross c P J g) + 3 * (joint p).E (cutPrice c P J g) +
      3 * (joint p).E (badWeight c P J g A) := by
  have h := (joint p).mono (square_loss (c := c) P q A g)
  simp only [Law.add,Law.const_mul] at h
  have r := exposure_identity e (held_compensate c g f) (p := p) (P := P)
    (fun U w u v => ⟨ok U w u v,a.compensate_mask A U w⟩)
  linarith only [h,r,signed_bound a e ok l b]


end Current

end PD3
