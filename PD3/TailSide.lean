module

public import PD3.ShortWinding
public import PD3.RankEnd

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Gap.Wind
variable {s : ℝ} {n K k : ℕ}

theorem length_small (s : ℝ) (n : ℕ) (ω : Ω) {i K : ℕ} (hi : K ≤ i) :
    lengthAt s n ω i ≤ volumeN n / (K+1) := by
  have h := (share_anti s n ω hi).trans (share_bound ..)
  rw [share,div_le_div_iff₀ (V_pos n) (by positivity),one_mul,V] at h
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos K)]
  exact_mod_cast h

theorem windTail_short (s : ℝ) (n K : ℕ) (ω : Ω) :
    windTail s n K ω ≤ shortEnergy s n (volumeN n / (K+1)) ω := by
  rw [windTail,sub_le_iff_le_add,Phi_rank,shortEnergy,sum_filter,← rank_sum]
  let cs := loops s n ω
  let a := fun i => terminal s n ω i 0 ^ 2
  have y : (∑ i ∈ range cs.card, if i < K then a i else 0) ≤ ∑ i ∈ range K, a i := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_range.mpr (mem_filter.mp h).2) fun _ _ _ => sq_nonneg _
  refine le_trans ?_ (add_le_add (le_refl _) y)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  dsimp only [a]
  by_cases e : i < K
  · rw [ite_eq_left e]
    exact le_add_of_nonneg_left (by split; exact energy_nonneg ..; exact le_rfl)
  have small := length_small s n ω (le_of_not_gt e)
  unfold lengthAt cycleAt at small
  rw [ite_eq_right e,add_zero,ite_eq_left small,terminal_sq]
  exact le_rfl

theorem volume_div_small (h : side n ≤ (K+1)^k) :
    (volumeN n / (K+1))^k * side n ≤ volumeN n ^ k :=
  (Nat.mul_le_mul_left _ h).trans (by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self ..) _)


end PD3
