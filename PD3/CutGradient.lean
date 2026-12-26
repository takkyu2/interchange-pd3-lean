module

public import PD3.TwoCuts

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace Damped
variable {A U V Z : Finset S} {r : ℝ} {x y : S}

def thinAt (c : Wiring S G) (p : G → Law Bool) (P A U : Finset S)
    (r M : ℝ) (x : S) :=
  x ∉ U ∧ ∀ z ∈ U, kernel c p P A r z x ≤ M

def toll (c : Wiring S G) (p : G → Law Bool) (P A U V : Finset S)
    (r : ℝ) (x y : S) :=
  spread c p (P ∪ U) A U r x y ^ 2 + spread c p (P ∪ V ∪ U) A U r x y ^ 2

omit [Fintype S] in
theorem toll_nonneg (c : Wiring S G) (p : G → Law Bool) (P A U V : Finset S)
    (r : ℝ) (x y : S) : 0 ≤ toll c p P A U V r x y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

variable (h : Grounded c p P) (a : 0 ≤ r) {M : ℝ}
include h a

theorem thinAt.mono (d : thinAt c p P A U r M x) (b : P ⊆ Q) :
    thinAt c p Q A U r M x :=
  ⟨d.1,fun z u => (kernel_mono h a A b z x).trans (d.2 z u)⟩

theorem variation_drop (d : thinAt c p P A U r M x) (y : S) :
    |dropAt c p P A U r y x - dropAt c p P A U r x x| ≤
      spread c p (P ∪ U) A U r x y * M := by
  have b : Grounded c p (P ∪ U) := h.enlarge subset_union_left
  by_cases e : x ∈ P
  · have t : x ∈ P ∪ U := mem_union_left _ e
    simp only [dropAt,opposite h a _ _ e,opposite b a _ _ t,spread,t,↓reduceIte,zero_mul,
      sub_zero,abs_zero,le_refl]
  rw [factor_drop h a,factor_drop h a,← sum_sub_distrib,spread,
    ite_eq_right (mt mem_union.mp (not_or.mpr ⟨e,d.1⟩)),variation,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro z hz
  rw [← sub_mul,abs_mul,abs_of_nonneg (nonneg h a A z x)]
  exact mul_le_mul_of_nonneg_left (d.2 z hz) (abs_nonneg _)

theorem one_cut (V : Finset S) (d : thinAt c p P A U r M x) (y : S) :
    (both c p P A U V r y x - both c p P A U V r x x)^2 ≤
      (2*M^2)*toll c p P A U V r x y := by
  have b : P ⊆ P ∪ V := subset_union_left
  have q := variation_drop h a d y
  have t := variation_drop (h.enlarge b) a (thinAt.mono h a d b) y
  have q' := pow_le_pow_left₀ (abs_nonneg _) q 2
  have t' := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,mul_pow] at q' t'
  have l := sq_nonneg ((dropAt c p P A U r y x - dropAt c p P A U r x x) +
    (dropAt c p (P ∪ V) A U r y x - dropAt c p (P ∪ V) A U r x x))
  unfold both toll
  linarith only [q',t',l]

theorem cut_gradient (d : thinAt c p P A U r M x ∨ thinAt c p P A V r M x) (y : S) :
    (both c p P A U V r y x - both c p P A U V r x x)^2 ≤
      (2*M^2)*(toll c p P A U V r x y + toll c p P A V U r x y) := by
  rcases d with t|t
  · exact (one_cut h a V t y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (toll_nonneg ..)) (by positivity))
  rw [both_comm c p P A U V]
  exact (one_cut h a U t y).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (toll_nonneg ..)) (by positivity))

end Damped

end Current

end PD3
