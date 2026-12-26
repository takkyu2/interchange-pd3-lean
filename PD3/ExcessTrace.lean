module

public import PD3.ExcessEntropy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P Q : Finset S}
namespace Damped
variable {A U V Z : Finset S} {r M : ℝ} {x y : S}

variable (h : Grounded c p P) (a : 0 ≤ r) (m : 1 ≤ M) (d : Z ⊆ P) (s : sealed c p Z)
  (b : carrying P A Z U V r ≤ M)
include h a m d s b

theorem excess_toll :
    ∑ x, (joint p).E (fun w => toll c p P A U V r x (c.perm w x)) ≤
      8 * (U.card * (Real.log M + 1)) := by
  have j : P ⊆ P ∪ U := subset_union_left
  have e : P ⊆ P ∪ V ∪ U := Subset.trans subset_union_left subset_union_left
  have t : P ∪ V ∪ U = P ∪ U ∪ V := by rw [union_assoc,union_comm V,← union_assoc]
  have q : (((P ∪ U) \ Z).card : ℝ) ≤ ((P ∪ U ∪ V) \ Z).card := by
    exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_union_left (s₂ := V)) (Subset.refl Z))
  have k := excess_energy (h.enlarge j) a m A U (d.trans j) s
    ((add_le_add_right q _).trans b)
  have l := excess_energy (h.enlarge e) a m A U (d.trans e) s (by rw [t]; exact b)
  simp only [toll,Law.add,sum_add_distrib]
  unfold freshEnergy row at k l
  linarith only [k,l]

variable {F : ℝ}
  (f : ∀ x, thinAt c p P A U r F x ∨ thinAt c p P A V r F x)
include f

theorem excess_gradient :
    freshEnergy c p (fun x y => both c p P A U V r y x - both c p P A U V r x x) ≤
      16*F^2*(U.card + V.card:ℝ)*(Real.log M+1) := by
  have t := excess_toll h a m d s b
  have u := excess_toll h a m d s (A := A) (U := V) (V := U) (by
    rw [show carrying P A Z V U r = carrying P A Z U V r by
      unfold carrying; rw [union_assoc,union_comm V,← union_assoc]]
    exact b)
  refine (sum_le_sum (s := univ) fun x _ => (joint p).mono fun w =>
    cut_gradient h a (f x) (c.perm w x)).trans ?_
  simp only [Law.const_mul,Law.add,← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add t u) (by positivity :
    (0:ℝ) ≤ 2*F^2)).trans_eq (by ring)

theorem excess_trace {g : S → S → ℝ} (u : ExactOff c p (P ∪ U) g)
    (v : ExactOff c p (P ∪ V) g) :
    traceWith c p g (kernel c p P A r) ^ 2 ≤
      energy c p P g * (16*F^2*(U.card + V.card:ℝ)*(Real.log M + 1)) := by
  rw [← select_both h a A u v]
  exact (centered_both h a _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (excess_gradient h a m d s b f)
    (sum_nonneg fun _ _ => (joint p).nonneg_E fun _ => sq_nonneg _))

end Damped
end Current

end PD3
