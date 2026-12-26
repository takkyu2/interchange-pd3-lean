module

public import PD3.PathSignal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks PD3.Normal
open scoped BoundedContinuousFunction
variable {s K θ : ℝ} {k n l : ℕ} {r : Fin l → Fin k} {u : Fin l → unitInterval}
  {ζ : Fin l → R3} {α : Fin k → ℝ} {β : ℝ}

open Stein Real
variable {G : Fin l → Fin l → ℝ}

open Marks VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {b : I → R3} {p : Fin k → ℝ} {M e d g : ℝ}

variable (r u)

def segments (ρ : Equiv.Perm I) (a : Fin k → I) :=
  fun j : Fin l => prefixSet ρ (a (r j)) (u j)

theorem prefix_weight (h : a ∈ launches S ρ k)
    (z : ∀ i, |props S ρ k i - p i| ≤ e) (i : Fin k) (t : unitInterval) :
    |shareOf S (prefixSet ρ (a i) t) - p i * (t:ℝ)| ≤ 1/(S.card:ℝ) + e := by
  rw [shareOf,prefix_card,launch_iff.mp h i]
  refine (abs_sub_le _ ((t:ℝ) * props S ρ k i) _).trans
    (add_le_add (tick_error (Nat.cast_nonneg _) t _) ?_)
  rw [mul_comm (p i),← mul_sub,abs_mul,abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans (z i)

theorem prefix_overlap (h : a ∈ launches S ρ k) (q : 0 ≤ e)
    (z : ∀ i, |props S ρ k i - p i| ≤ e) (i j : Fin k) (t v : unitInterval) :
    |shareOf S (prefixSet ρ (a i) t ∩ prefixSet ρ (a j) v) -
      (if i = j then p i * min (t:ℝ) (v:ℝ) else 0)| ≤ 1/(S.card:ℝ) + e := by
  split
  · next h' =>
    subst j
    rw [prefix_inter]
    exact prefix_weight h z i (min t v)
  next h' =>
    rw [disjoint_iff_inter_eq_empty.mp (prefix_split h h' t v),shareOf,card_empty,
      Nat.cast_zero,zero_div,sub_self,abs_zero]
    positivity

omit [Fintype I] [DecidableEq I] in
theorem part_unit {B : Finset I} (p : B ⊆ S) : |shareOf S B| ≤ 1 := by
  rw [shareOf,abs_of_nonneg (by positivity)]
  rcases (Nat.cast_nonneg (α := ℝ) S.card).eq_or_lt with h|h
  · rw [← h,div_zero]; exact zero_le_one
  exact (div_le_one h).mpr (Nat.cast_le.mpr (card_le_card p))

theorem prefix_form (h : a ∈ launches S ρ k) (q : 0 ≤ e)
    (z : ∀ i, |props S ρ k i - p i| ≤ e) (x : ∀ i, |p i| ≤ 1)
    (m : 0 ≤ M) (v : ∀ i j, |G i j| ≤ M) :
    |blockVar S (segments r u ρ a) G - frameQuad p r u G| ≤
      vol (Fin l) * (vol (Fin l) * (3*(1/(S.card:ℝ)+e)*M)) := by
  have c : 0 ≤ vol (Fin l) := Nat.cast_nonneg _
  unfold blockVar segments frameQuad
  refine sum_lip (by positivity) (fun i => sum_lip (by positivity) (fun j => ?_) univ) univ
  rw [← sub_mul,abs_mul]
  refine mul_le_mul ?_ (v i j) (abs_nonneg _) (by positivity)
  rw [sub_sub_sub_comm]
  refine (abs_sub ..).trans ?_
  rw [show ∀ a : ℝ, 3*a = a+(a+a) from fun _ => by ring]
  refine add_le_add (prefix_overlap h q z _ _ _ _) ((abs_sub_le _
    (p (r i) * (u i:ℝ) * shareOf S (prefixSet ρ (a (r j)) (u j))) _).trans ?_)
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
  have d : |p (r i) * (u i:ℝ)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (u i).2.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (u i).2.2).trans (x _)
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (part_unit
    (prefix_live h _ _))).trans (prefix_weight h z _ _))
      ((mul_le_of_le_one_left (abs_nonneg _) d).trans (prefix_weight h z _ _))

end ArcRoot

end PD3
