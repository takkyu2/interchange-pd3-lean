module

public import PD3.CutGradient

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

def carrying (P A Z U V : Finset S) (r : ℝ) :=
  r*A.card + ((P ∪ U ∪ V) \ Z).card

variable (h : Grounded c p P) (a : 0 ≤ r) {M : ℝ}
include h a

theorem toll_sum (A U V : Finset S) (d : Z ⊆ P) (s : sealed c p Z) :
    ∑ x, (joint p).E (fun w => toll c p P A U V r x (c.perm w x)) ≤
      8 * (carrying P A Z U V r * entropyBound U) := by
  have b : P ⊆ P ∪ U := subset_union_left
  have e : P ⊆ P ∪ V ∪ U := Subset.trans subset_union_left subset_union_left
  have k := spread_energy (h.enlarge b) a A U (d.trans b) s
  have l := spread_energy (h.enlarge e) a A U (d.trans e) s
  have t : P ∪ V ∪ U = P ∪ U ∪ V := by rw [union_assoc,union_comm V,← union_assoc]
  have q : (((P ∪ U) \ Z).card : ℝ) ≤ ((P ∪ U ∪ V) \ Z).card := by
    exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_union_left (s₂ := V)) (Subset.refl Z))
  have j := mul_le_mul_of_nonneg_right q (zero_le_one.trans (entropy_ge U))
  simp only [toll,Law.add,sum_add_distrib,carrying]
  unfold freshEnergy row at k l
  rw [t] at l
  conv_lhs => rhs; rw [t]
  linarith only [k,l,j]

theorem gradient_cost (d : Z ⊆ P) (s : sealed c p Z)
    (f : ∀ x, thinAt c p P A U r M x ∨ thinAt c p P A V r M x) :
    freshEnergy c p (fun x y => both c p P A U V r y x - both c p P A U V r x x) ≤
      16*M^2*carrying P A Z U V r*(entropyBound U+entropyBound V) := by
  have t := toll_sum h a A U V d s
  have u := toll_sum h a A V U d s
  rw [show carrying P A Z V U r = carrying P A Z U V r by
    unfold carrying; rw [union_assoc,union_comm V,← union_assoc]] at u
  refine (sum_le_sum (s := univ) fun x _ => (joint p).mono fun w =>
    cut_gradient h a (f x) (c.perm w x)).trans ?_
  simp only [Law.const_mul,Law.add,← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add t u) (by positivity :
    (0:ℝ) ≤ 2*M^2)).trans_eq (by ring)

/- No walk expansion or homology filter is used. The choice of the
more distant of the two cuts can be made separately for each source. -/
theorem short_trace (d : Z ⊆ P) (s : sealed c p Z)
    (f : ∀ x, thinAt c p P A U r M x ∨ thinAt c p P A V r M x)
    {g : S → S → ℝ} (u : ExactOff c p (P ∪ U) g) (v : ExactOff c p (P ∪ V) g) :
    traceWith c p g (kernel c p P A r) ^ 2 ≤
      energy c p P g *
        (16*M^2*carrying P A Z U V r*(entropyBound U+entropyBound V)) := by
  rw [← select_both h a A u v]
  exact (centered_both h a _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (gradient_cost h a d s f)
    (sum_nonneg fun _ _ => (joint p).nonneg_E fun _ => sq_nonneg _))

end Damped

end Current

end PD3
