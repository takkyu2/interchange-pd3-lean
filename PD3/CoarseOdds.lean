module

public import PD3.CoarseArrival

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

theorem missed_pair (h : B ⊆ S) (u : i ∈ S \ B) (v : j ∈ S \ B) (d : i ≠ j) :
    (shuffle S).E (fun σ => ind (arrival σ B i = none) * ind (arrival σ B j = none)) ≤
      2/((B.card:ℝ)+1)^2 := by
  obtain ⟨hi,e⟩ := mem_sdiff.mp u
  obtain ⟨hj,f⟩ := mem_sdiff.mp v
  let U := insert i (insert j B)
  have r : U ⊆ S := insert_subset hi (insert_subset hj h)
  have a : i ∈ U := mem_insert_self ..
  have b : j ∈ U := mem_insert_of_mem (mem_insert_self ..)
  have c : U.card = B.card + 1 + 1 := by
    unfold U
    rw [card_insert_of_notMem (by simp [e,d]),
      card_insert_of_notMem f]
  refine (Law.mono (shuffle S) (double_miss e f d)).trans ?_
  change (shuffle S).E (fun σ => duo U i j i j σ + duo U i j j i σ) ≤ _
  rw [Law.add,pair_tip r a b d a (mem_erase.mpr ⟨d.symm,b⟩),
    pair_tip r a b d b (mem_erase.mpr ⟨d,a⟩),card_erase_of_mem a,card_erase_of_mem b,c]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  rw [← add_div,← add_div,div_div,one_add_one_eq_two,pow_two]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem twin (e : i ∉ B) (f : j ∉ B) (d : i ≠ j) (σ : Perm I) :
    let U := insert i (insert j B)
    ind (arrival σ B i = arrival σ B j) ≤
      (ind (tip σ U i = i) + ind (tip σ U i = j)) +
      (ind (tip σ U j = i) + ind (tip σ U j = j)) := by
  intro U
  have r := (ind_mem (tip σ U i = i)).1
  have s := (ind_mem (tip σ U i = j)).1
  have t := (ind_mem (tip σ U j = i)).1
  have w := (ind_mem (tip σ U j = j)).1
  by_cases h : arrival σ B i = arrival σ B j
  · rw [ind_true h]
    rcases (two_exits e f d σ).1 h with a|a|a|a <;> rw [ind_true a] <;> linarith
  rw [ind_false h]
  exact add_nonneg (add_nonneg r s) (add_nonneg t w)

theorem same_group (h : B ⊆ S) (u : i ∈ S \ B) (v : j ∈ S \ B) (d : i ≠ j) :
    (shuffle S).prob (fun σ => arrival σ B i = arrival σ B j) ≤ 4/((B.card:ℝ)+1) := by
  obtain ⟨hi,e⟩ := mem_sdiff.mp u
  obtain ⟨hj,f⟩ := mem_sdiff.mp v
  let U := insert i (insert j B)
  have r : U ⊆ S := insert_subset hi (insert_subset hj h)
  have a : i ∈ U := mem_insert_self ..
  have b : j ∈ U := mem_insert_of_mem (mem_insert_self ..)
  have c : U.card = B.card + 1 + 1 := by
    unfold U
    rw [card_insert_of_notMem (by simp [e,d]),card_insert_of_notMem f]
  refine (Law.mono (shuffle S) (twin e f d)).trans ?_
  have t (x y) (m : x ∈ U) (n : y ∈ U) :
      (shuffle S).E (fun σ => ind (tip σ U x = y)) = 1/U.card := single_tip r m n
  rw [Law.add,Law.add,Law.add,t i i a a,t i j a b,t j i b a,t j j b b,c]
  simp only [Nat.cast_add,Nat.cast_one,← add_div]
  norm_num
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

end Coarse
end Marks

end PD3
