module

public import PD3.Normalize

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

theorem scale_error {m t r d e z g q A : ℝ}
    (p : 0 < m) (h : 0 < r) (k : 0 < d) (u : d ≤ t) (l : 0 ≤ g)
    (x : |z - t / m * r * r / m| ≤ e)
    (cap : m^2 / (r^2 * t) ≤ A)
    (v : q ≤ z * (m^2 / (r^2*t))) (f : z * (m^2/(r^2*(t+g))) ≤ q) :
    |1-q| ≤ A*e + g/d := by
  have t₀ := k.trans_le u
  have w₀ : 0 < t+g := by positivity
  have e₀ := (abs_nonneg _).trans x
  have k₁ : m^2/(r^2*(t+g)) ≤ A := (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right l) (sq_nonneg r))).trans cap
  have j : g/(t+g) ≤ g/d :=
    div_le_div_of_nonneg_left l k (by linarith)
  have y : t / m * r * r / m * (m^2 / (r^2*t)) = 1 := by field_simp
  have y' : t / m * r * r / m * (m^2 / (r^2*(t+g))) = 1-g/(t+g) := by field_simp; ring
  rw [abs_le] at x ⊢
  constructor
  · have a := (mul_le_mul_of_nonneg_left x.2 (by positivity :
      0 ≤ m^2/(r^2*t))).trans (mul_le_mul_of_nonneg_right cap e₀)
    linarith only [a,y,v,div_nonneg l k.le]
  have a := (mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.mp x.1)
    (by positivity : 0 ≤ m^2/(r^2*(t+g))))
  linarith only [a,y',f,mul_le_mul_of_nonneg_right k₁ e₀,j]

theorem deficit {g : ℕ} (u : 0 < r) (h : 0 < D) (o : S.order = pre ++ l)
    (n : ∀ w, Network (flow S p l w)) (t : Ready (turn S w) r x y)
    (s : Fine.dense (turn S w) P g) (z : 2*g ≤ r)
    (v : D ≤ total (flow S p l w) (turn S w) P) :
    |1-rowSum S p l w P test x y r D| ≤ ind (¬Robust S l test x y r w) +
      (vol X^2 / ((r:ℝ)^2*D)*(4*loss (flow S p l w) (turn S w) P + 96*g + 16*P.card) +
      (32*g)/D) := by
  have l₁ := t.1
  have l₂ := t.2.1
  have a := s.active (by omega : g ≤ r) l₁
  have b := s.active (by omega : g ≤ r) l₂
  have f := fits a l₁
  have c : 2*(g:ℝ) ≤ volume (turn S w) P := (by exact_mod_cast z : 2*(g:ℝ) ≤ r).trans f
  have j : 0 < (r:ℝ) := Nat.cast_pos.mpr u
  have p₀ := j.trans_le f
  have e := (n w).segment_bound s.small c p₀ a b l₁ l₂
  have m := upper_cap S p l w P r D u h
  have i := row_max S p l w P test x y r D u h l₁ l₂
  simp only [upper,max_eq_right v] at m i
  unfold rate at e
  have a₁ : 0 ≤ segment (flow S p l w) (turn S w) P x y r :=
    ((n w).cuts (turn S w) P).bounds _ _ |>.1
  have a₂ : lower S p l w P r g ≤
      volume (turn S w) P ^ 2 / ((r:ℝ)^2 * total (flow S p l w) (turn S w) P) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by positivity) (h.trans_le v))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  have d := scale_error p₀ j h v (by positivity : (0:ℝ) ≤ 32*g) e m i
  by_cases k : Robust S l test x y r w
  · exact le_add_of_nonneg_of_le (ind_mem _).1
      (d (row_min S p l w P test x y r D u h o n s.small v l₁ l₂ k))
  rw [ind_true k,abs_le]
  have y₀ := row_nn S p l w P test x y r D h
  have a₀ := loss_nn (flow S p l w) (turn S w) P
  have n₀ : 0 ≤ vol X := Nat.cast_nonneg _
  have e₀ := scale_error p₀ j h v (by positivity : (0:ℝ) ≤ 32*g) e m le_rfl
    (mul_le_mul_of_nonneg_left a₂ a₁)
  constructor
  · linarith only [i,(abs_le.mp e₀).1]
  exact (sub_le_self _ y₀).trans (le_add_of_nonneg_right (by positivity))

theorem fallback (u : 0 < r) (h : 1 ≤ D) (t : Ready (turn S w) r x y)
    (nw : Network (flow S p l w)) :
    |1-rowSum S p l w P test x y r D| ≤ 1 + 8*vol X^3 := by
  have hp := zero_lt_one.trans_le h
  have i := row_max S p l w P test x y r D u hp t.1 t.2.1
  have b := (nw.cuts (turn S w) P).bounds (path (turn S w) x r \ P)
    (path (turn S w) y r \ P)
  have d : segment (flow S p l w) (turn S w) P x y r ≤ 8*vol X :=
    b.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) (by norm_num))
  have v := (upper_cap S p l w P r D u hp).trans (div_le_self (sq_nonneg _)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (show 1 ≤ r from u))) h))
  have z := i.trans (mul_le_mul d v (upper_nonneg S p l w P r D hp)
    (by unfold vol; positivity))
  rw [abs_le]
  have e : 0 ≤ vol X := Nat.cast_nonneg _
  constructor <;> linarith [row_nn S p l w P test x y r D hp,show 0 ≤ vol X^3 by positivity]

end Pulse

end PD3
