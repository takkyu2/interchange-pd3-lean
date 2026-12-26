module

public import PD3.PoolNested
public import Mathlib.Data.Nat.Dist

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Pool

open Toth34 Toth34.Readers
variable {Ω A B C : Type} [Fintype Ω] (P : Law Ω) {F : Ω → A} {G : Ω → B}
  {H : Ω → C} {f g : Ω → ℝ} {x y : Ω} {a b t : ℝ}

variable {M N R : ℕ} {s : ℕ → Ω → Ω}

def Mix (F : Ω → A) (s : ℕ → Ω → Ω) (M R : ℕ) (b a : ℝ) :=
  ∀ g : Ω → ℝ, Refines F g → (∀ x, 0 < P.mass x → |g x| ≤ b) →
    ∀ i < R, ∀ j < R, M < Nat.dist i j →
      P.E (fun x => g (s i x)*g (s j x)) ≤ (P.E g)^2 + a^2

theorem carried {u : Ω → Ω} (h : Preserves P u) (e : 0 < P.mass x) :
    0 < P.mass (u x) := by
  have w := h (fun y => ind (y = u x))
  have l : 0 < P.E (fun y => ind (u y = u x)) := P.cell_pos u e
  rw [w] at l
  simpa [Law.E,ind] using l

theorem segment_row (l : N ≤ R) (w : Mix P F s M R b a)
    (k : ∀ i < R, Preserves P (s i)) (q : Refines F g)
    (h : ∀ x, 0 < P.mass x → |g x| ≤ b)
    (v : |P.E g| ≤ a) (i : ℕ) (hi : i < N) :
    (∑ j ∈ range N, P.E (fun x => g (s i x)*g (s j x))) ≤
      (2*(M:ℝ)+1)*b^2 + R*(2*a^2) := by
  let U := (range N).filter (fun j => Nat.dist i j ≤ M)
  have size : (U.card:ℝ) ≤ 2*(M:ℝ)+1 := by
    have p : U ⊆ Icc (i-M) (i+M) := by
      intro j hj
      rw [mem_Icc]
      have := (mem_filter.mp hj).2
      unfold Nat.dist at this
      omega
    have t := card_le_card p
    rw [Nat.card_Icc] at t
    exact_mod_cast (show U.card ≤ 2*M+1 by omega)

  rw [← sum_filter_add_sum_filter_not (range N) (fun j => Nat.dist i j ≤ M)]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum (g := fun _ => b^2) fun j hj => ?_).trans ?_
    · rw [← P.const (b^2)]
      refine P.mono_on fun x hx => ?_
      have f := h _ (carried P (k i (hi.trans_le l)) hx)
      have r := h _ (carried P (k j ((mem_range.mp (mem_filter.mp hj).1).trans_le l)) hx)
      refine (le_abs_self _).trans ?_
      rw [abs_mul,sq]
      exact mul_le_mul f r (abs_nonneg _) ((abs_nonneg _).trans f)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right size (sq_nonneg _)
  refine (sum_le_sum (g := fun _ => 2*a^2) fun j hj => ?_).trans ?_
  · have t := mem_filter.mp hj
    exact (w g q h i (hi.trans_le l) j ((mem_range.mp t.1).trans_le l)
      (lt_of_not_ge t.2)).trans (by
        have z := pow_le_pow_left₀ (abs_nonneg _) v 2
        rw [sq_abs] at z
        linarith)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_filter_le ..).trans ((card_range _).le.trans l))) (by positivity)

theorem segment (l : N ≤ R) (w : Mix P F s M R b a)
    (k : ∀ i < R, Preserves P (s i)) (q : Refines F g)
    (h : ∀ x, 0 < P.mass x → |g x| ≤ b)
    (v : |P.E g| ≤ a) (ha : 0 ≤ a)
    (r : (2*(M:ℝ)+1)*b^2 ≤ R*a^2) :
    norm₁ P (fun x => ∑ i ∈ range N, g (s i x)) ≤ 2*R*a := by
  refine le_of_sq_le_sq ((exp_rms P _).trans ?_) (by positivity)
  have e (x) : (∑ i ∈ range N, g (s i x))^2 =
      ∑ i ∈ range N, ∑ j ∈ range N, g (s i x)*g (s j x) := by
    rw [sq,sum_mul]
    simp only [mul_sum]
  simp only [e,Law.sum]
  refine (sum_le_sum (s := range N) fun i hi =>
    segment_row P l w k q h v i (mem_range.mp hi)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  apply le_trans (mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr l)
    (add_le_add r le_rfl) (by positivity) (by positivity))
  linarith only [sq_nonneg (R*a)]

theorem short_sum (l : N ≤ R) (w : Mix P F s M R b a)
    (k : ∀ i < R, Preserves P (s i))
    (h : Refines G F) (j : ∀ i < R, Refines (G ∘ s i) H)
    (hf : ∀ x, 0 < P.mass x → |f x| ≤ b) (v : |P.E f| ≤ a)
    (ha : 0 ≤ a) (r : (2*(M:ℝ)+1)*b^2 ≤ R*a^2)
    (m : score P G f - score P F f ≤ a^2) :
    norm₁ P (avg P H (fun x => ∑ i ∈ range N, f (s i x))) ≤ 3*R*a := by
  have t := forecast P (range N) s (fun i hi => k i ((mem_range.mp hi).trans_le l)) h
    (fun i hi => j i ((mem_range.mp hi).trans_le l)) f ha m
  rw [card_range] at t
  have u : ∀ x, 0 < P.mass x → |avg P F f x| ≤ b := by
    intro x hx
    exact (avg_abs P F f x).trans ((avg_mono P F x (g := fun _ => b)
      fun y hy _ => hf y hy).trans_eq (avg_unit P F hx b))
  have e := segment P l w k (avg_local P F f) u
    (by rwa [avg_total]) ha r
  linarith only [t,e,mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr l) ha]

theorem difference_norm (L : ℕ) (k : ∀ i < L, Preserves P (s i))
    (e : norm₁ P (f - g) ≤ a) (H : Ω → C) :
    norm₁ P (avg P H (fun x => ∑ i ∈ range L, f (s i x)) -
      avg P H (fun x => ∑ i ∈ range L, g (s i x))) ≤ L*a := by
  rw [show _ - _ = avg P H (fun x => (∑ i ∈ range L, f (s i x)) -
    ∑ i ∈ range L, g (s i x)) from (avg_sub P H _ _).symm]
  apply (avg_contract P H _).trans
  simp only [← sum_sub_distrib]
  refine (norm_list P (range L) (fun i => (f-g) ∘ s i)).trans ?_
  exact (sum_le_sum (s := range L) fun i hi =>
    (norm_shift P (k i (mem_range.mp hi)) (f-g)).trans_le e).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

end Gap.Pool

end PD3
