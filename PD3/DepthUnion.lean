module

public import PD3.DepthPins

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Wind
open Current Canopy Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  (S : Schedule I X) (p : I → Law Bool) {q t m : ℝ}

theorem two_costs (h : 2 ≤ t) {n u v : ℕ} (k : v+u = n) :
    min ((1/t^104)^v) (((1/t)^1000)^u) ≤ ((1/t)^91)^n := by
  have a : 0 < t := by linarith
  have b : 0 ≤ 1/t := by positivity
  have c : 1/t ≤ 1 := (div_le_one a).mpr (by linarith)
  rw [← pow_mul,← pow_mul,show 1/t^104 = (1/t)^104 by rw [div_pow,one_pow],← pow_mul]
  rcases le_total (91*n) (104*v) with r|r
  · exact min_le_of_left_le (pow_le_pow_of_le_one b c r)
  exact min_le_of_right_le (pow_le_pow_of_le_one b c (by omega))

omit [Fintype X] in
theorem merge_price {Ω : Type} [Fintype Ω] (μ : Law Ω) (O H : Ω → Finset X)
    (h : 2 ≤ t) (T : Finset X)
    (d : ∀ U ⊆ T, μ.prob (fun w => U ⊆ O w) ≤ (1/t^104)^U.card)
    (z : ∀ U ⊆ T, μ.prob (fun w => U ⊆ H w) ≤ ((1/t)^1000)^U.card) :
    μ.prob (fun w => T ⊆ O w ∪ H w) ≤ ((1/t)^90)^T.card := by
  have a : 0 < t := by linarith
  let E := fun (U : Finset X) (w : Ω) => T \ U ⊆ O w ∧ U ⊆ H w
  have m (U) (b : U ∈ T.powerset) : μ.prob (E U) ≤ ((1/t)^91)^T.card := by
    have v := mem_powerset.mp b
    apply le_trans _ (two_costs h (card_sdiff_add_card_eq_card v))
    exact le_min ((μ.prob_mono fun _ g => g.1).trans (d _ sdiff_subset))
      ((μ.prob_mono fun _ g => g.2).trans (z _ v))
  apply le_trans _ ((sum_le_sum m).trans ?_)
  · apply μ.prob_le_sum _ E
    intro w u
    refine ⟨T ∩ H w,mem_powerset.mpr inter_subset_left,?_,inter_subset_right⟩
    intro x hx
    obtain ⟨v,k⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (u v)).resolve_right (fun g => k (mem_inter.mpr ⟨v,g⟩))
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_succ (1/t) 90,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one a).mpr h)

omit [Fintype X] [DecidableEq X] in
theorem test_capacity {U : Finset X} (a : Levels) (h : U.card ≤ 6*2^j) :
    Levels.count U.card a.δ ≤ capacity a j := by
  have c : (U.card:ℝ) ≤ 24*2^j :=
    by exact_mod_cast h.trans (Nat.mul_le_mul_right _ (by decide : 6 ≤ 24))
  unfold Levels.count
  calc
    _ ≤ 1024*(24*2^j)/a.δ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c (by norm_num)) a.pos.le
    _ = 1024*24 / a.δ * 2^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mult_bounds a j).2.2.2 (by positivity)

end Wind
end Gap

end PD3
