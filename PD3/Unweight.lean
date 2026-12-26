module

public import PD3.Deficit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Contact Gap
namespace Pulse

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (S : Schedule I X) (p : I → Law Bool) (l : List I) (w : I → Bool)
  {x y a b : X} {i : I} {G : Ground X} {d q : ℝ}

open Two Splice

variable (P : Finset X) (test : (I → Bool) → Prop) (x y : X) (r : ℕ) (D : ℝ)
  {k j : ℕ} {pre : List I}

theorem payoff_zero (o : S.order = pre ++ l) (t : Supported S test x y r)
    (F : (I → Bool) → ℝ)
    (alt : ∀ w k j i, k < r → j < r → i ∈ l →
      test w → test (flip w i) → usable S l w (output S w x k) (output S w y j) i →
      F (flip w i) = -F w) :
    (joint p).E (fun w => rowSum S p l w P test x y r D * F w) = 0 := by
  have y' := weighted_reversal S p l P test x y r D o t F (fun w => -F w)
    (fun w k j i hk hj hi a => by
      rw [alt w k j i hk hj hi a.1 a.2.1 a.2.2.2,neg_neg])
  simp only [mul_neg,Law.neg] at y'
  linarith

def boundary (w : I → Bool) := test w ∧ ¬Robust S l test x y r w

def estimate (X : Type) [Fintype X] (r g : ℕ) (D m loss outage : ℝ) :=
  (1 + 8*vol X^3) * outage + (vol X^2 / ((r:ℝ)^2*D)*(4*loss + 96*g + 64*m) + (32*g)/D)

variable {m : ℝ} {g : ℕ}

omit [DecidableEq X] in
theorem estimate_nn (r g : ℕ) {D A B : ℝ} (h : 0 ≤ D) (z : 0 ≤ m) (u : 0 ≤ A) (v : 0 ≤ B) :
    0 ≤ estimate X r g D m A B := by unfold estimate vol; positivity

theorem term (u : 0 < r) (h : 1 ≤ D) (o : S.order = pre ++ l)
    (n : ∀ w, Network (flow S p l w)) (t : Supported S test x y r)
    (z : 2*g ≤ r) (m₀ : 0 ≤ m) (good : Prop)
    (a : good → Fine.dense (turn S w) P g ∧ (P.card:ℝ) ≤ 4*m ∧
      D ≤ total (flow S p l w) (turn S w) P)
    (F : ℝ) (f : |F| ≤ 1) (van : ¬test w → F = 0) :
    |F - rowSum S p l w P test x y r D * F| ≤ ind (boundary S l test x y r w) +
      estimate X r g D m (ind good * loss (flow S p l w) (turn S w) P) (ind (¬good)) := by
  have d := zero_lt_one.trans_le h
  have c := loss_nn (flow S p l w) (turn S w) P
  by_cases b : test w
  case neg =>
    rw [van b,mul_zero,sub_zero,abs_zero]
    exact add_nonneg (ind_mem _).1 (estimate_nn _ _ d.le m₀
      (mul_nonneg (ind_mem _).1 c) (ind_mem _).1)
  rw [← one_sub_mul,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) f).trans ?_
  by_cases k : good
  · obtain ⟨s,v,q⟩ := a k
    simp only [estimate,ind_true k,one_mul,ind_false (not_not.mpr k),mul_zero,zero_add,
      boundary,b,true_and]
    refine (deficit S p l w P test x y r D u d o n (t _ b) s z q).trans ?_
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
      (by linarith only [v]) (by positivity)) le_rfl)
  refine (fallback S p l w P test x y r D u h (t _ b) (n w)).trans ?_
  unfold estimate
  rw [ind_true k,mul_one,ind_false k,zero_mul]
  exact le_add_of_nonneg_of_le (ind_mem _).1 (le_add_of_nonneg_right (by positivity))

theorem absolute {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) :
    |μ.E f| ≤ μ.E (fun w => |f w|) := by
  unfold Law.E
  exact (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun w _ => by
    rw [abs_mul,abs_of_nonneg (μ.nonneg _)])

omit [DecidableEq X] in
theorem mean_price {Ω : Type} [Fintype Ω] (μ : Law Ω) (f b : Ω → ℝ) (A B : ℝ)
    (d : 0 ≤ D) (t : μ.E f ≤ A) (l : μ.E b ≤ B) :
    μ.E (fun w => estimate X r g D m (f w) (b w)) ≤ estimate X r g D m A B := by
  simp only [estimate,Law.add,Law.const_mul,Law.const]
  exact add_le_add (mul_le_mul_of_nonneg_left l (by unfold vol; positivity))
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left t (by norm_num)) le_rfl) le_rfl) (by positivity)) le_rfl)

theorem unweight (u : 0 < r) (h : 1 ≤ D) (o : S.order = pre ++ l)
    (n : ∀ w, Network (flow S p l w)) (t : Supported S test x y r)
    (z : 2*g ≤ r) (m₀ : 0 ≤ m)
    (F : (I → Bool) → ℝ) (f : ∀ w, |F w| ≤ 1)
    (van : ∀ w, ¬test w → F w = 0)
    (alt : ∀ w k j i, k < r → j < r → i ∈ l →
      test w → test (flip w i) → usable S l w (output S w x k) (output S w y j) i →
      F (flip w i) = -F w)
    (good : SampleSpace I X → Prop)
    (a : ∀ y, good y → Fine.dense (turn S y.2) y.1 g ∧ (y.1.card:ℝ) ≤ 4*m ∧
      D ≤ total (flow S p l y.2) (turn S y.2) y.1)
    (A B : ℝ)
    (y₁ : (rateLaw X p m).E (fun y => ind (good y) * loss (flow S p l y.2)
      (turn S y.2) y.1) ≤ A)
    (y₂ : (rateLaw X p m).prob (fun y => ¬good y) ≤ B) :
    |(joint p).E F| ≤ (joint p).prob (boundary S l test x y r) + estimate X r g D m A B := by
  let μ := rateLaw X p m
  let H := fun w : SampleSpace I X =>
    F w.2 - rowSum S p l w.2 w.1 test x y r D * F w.2
  have j : μ.E H = (joint p).E F := by
    rw [show μ = rateLaw X p m from rfl,rateLaw,Law.pair_E]
    simp only [H,Law.sub,payoff_zero S p l _ test x y r D o t F alt,sub_zero,Law.const]
  rw [← j]
  refine (absolute μ H).trans ((μ.mono (fun w => term S p l w.2 w.1 test x y r D
    u h o n t z m₀ (good w) (a w) (F w.2) (f _) (van _))).trans ?_)
  rw [Law.add]
  refine add_le_add ?_ (mean_price r D μ _ _ _ _ (zero_le_one.trans h) y₁ y₂)
  rw [show μ = rateLaw X p m from rfl,rateLaw,Law.pair_E]
  simp only [Law.const]; exact le_rfl

end Pulse

end PD3
