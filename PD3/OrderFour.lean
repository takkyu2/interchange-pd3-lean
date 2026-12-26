module

public import PD3.OrderOutside

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Splice Two Ewens
namespace Marks
open Equiv.Perm
open Nat (factorial choose)
variable {I : Type} [Fintype I] [DecidableEq I] {i j a b : I} {S A : Finset I}
  {σ : Equiv.Perm I} {k t : ℕ} {P : Finset I}

def fourWeight (i j a b : I) :=
  7 + 5 * ind (i=j) + 5 * ind (a=b) + ind (i=a) + ind (i=b) +
  ind (j=a) + ind (j=b) + 7 * ind (i=j) * ind (a=b) +
  3 * ind (i=a) * ind (j=b) + 3 * ind (j=a) * ind (i=b) -
  2 * ind (i=j) * ind (i=a) - 2 * ind (i=j) * ind (i=b) -
  2 * ind (i=a) * ind (a=b) - 2 * ind (j=a) * ind (a=b) -
  2 * ind (i=j) * ind (i=a) * ind (i=b)

omit [Fintype I] in
set_option maxHeartbeats 1200000 in
theorem equality_patterns (i j a b : I) :
    12 * (2 * reciprocalCard {i,j,a,b} + (1+ind (a=b)) *
      (reciprocalCard {i,j} - reciprocalCard {i,j,a} - reciprocalCard {i,j,b} + reciprocalCard {i,j,a,b})) =
      fourWeight i j a b := by
  by_cases hij : i = j
  · subst i
    by_cases hja : j = a
    · subst j
      by_cases hab : a = b
      · subst a
        norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    by_cases hjb : j = b
    · subst j
      by_cases hab : a = b
      · subst a
        norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    by_cases hab : a = b
    · subst a
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
  by_cases hia : i = a
  · subst i
    by_cases hja : j = a
    · subst j
      by_cases hab : a = b
      · subst a
        norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    by_cases hjb : j = b
    · subst j
      by_cases hab : a = b
      · subst a
        norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    by_cases hab : a = b
    · subst a
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
  by_cases hib : i = b
  · subst i
    by_cases hja : j = a
    · subst j
      by_cases hab : a = b
      · subst a
        norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    by_cases hjb : j = b
    · subst j
      by_cases hab : a = b
      · subst a
        norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    by_cases hab : a = b
    · subst a
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
  by_cases hja : j = a
  · subst j
    by_cases hab : a = b
    · subst a
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
  by_cases hjb : j = b
  · subst j
    by_cases hab : a = b
    · subst a
      norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
    norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
  by_cases hab : a = b
  · subst a
    norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]
  norm_num [reciprocalCard, fourWeight, ind, card_insert_of_notMem, *]

theorem kernel_four (hi : i ∈ S) (hj : j ∈ S) (ha : a ∈ S) (hb : b ∈ S) :
    24 * (shuffle S).E (fun σ => kernel σ i j * kernel σ a b) =
      fourWeight i j a b := by
  rw [show (24:ℝ) = 12*2 by norm_num,mul_assoc,product_mean hi hj ha hb,equality_patterns]

end Marks

end PD3
