module

public import PD3.Separate
public import PD3.OuterRisk

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Alarm

variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J j k r R : ℕ} (C : Chart 3 N G) {q : ℝ}


theorem sparse_part {U T : Finset X} (t : Sparse G B 2 T) (h : U ⊆ T) :
    Sparse G B 2 U :=
  fun x j => (card_le_card (inter_subset_inter_right h)).trans (t x j)

include C in
theorem hot_sparse {S : Schedule I X} (p : I → Law Bool) (b : 100000 ≤ B)
    (g : ∀ i, S.edge i ∈ G.edges) {l : List I} {u : ℝ} (a : 0 ≤ u) (c : u ≤ 1)
    (d : ∀ x, (joint p).prob (fun w => x ∈ hot G (B^j) q S l w) ≤ u^(6*2^(j+1)))
    {T : Finset X} (t : Sparse G B 2 T) :
    (joint p).prob (fun w => T ⊆ hot G (B^j) q S l w) ≤ u^T.card := by
  obtain ⟨U,h,e,v⟩ := separated_subset C T (4*B^j+34)
  have k (x) : (T ∩ ball G x (4*B^j+34)).card ≤ 6*2^(j+1) := by
    have z := scale_growth b j
    have w : 0 < B^j := pow_pos (by omega) _
    apply le_trans _ (t x (j+1))
    refine card_le_card (fun y hy =>
      mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_ball.mpr ?_⟩)
    exact (mem_ball.mp (mem_inter.mp hy).2).trans (by omega)
  have s : T.card ≤ U.card * (6*2^(j+1)) :=
    (card_le_card v).trans (card_biUnion_le_card_mul _ _ _ (fun x _ => k x))
  refine ((joint p).prob_mono (fun _ l => h.trans l)).trans
    ((product_bound C S p g (pow_nonneg a _) d e).trans ?_)
  rw [← pow_mul,mul_comm]
  exact pow_le_pow_of_le_one a c s

theorem prices {t : ℝ} (h : 2 ≤ t) {n u v : ℕ} (k : v+u = n) :
    min ((2*(1/t^104))^(v-1)) (((1/t)^1000)^u) ≤
      t^103 * ((1/t)^91)^n := by
  have a : 0 < t := by linarith
  have b : 0 ≤ 1/t := by positivity
  have c : 1/t ≤ 1 := (div_le_one a).mpr (by linarith)
  rcases le_total (91*n) (1000*u) with r|r
  · apply min_le_of_right_le
    rw [← pow_mul,← pow_mul]
    exact (pow_le_pow_of_le_one b c r).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith)))
  apply min_le_of_left_le
  have f : 2*(1/t^104) ≤ (1/t)^103 := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,pow_succ t 103]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ t]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine (pow_le_pow_left₀ (by positivity) f _).trans ?_
  rw [← pow_mul,← pow_mul,← div_le_iff₀' (by positivity : 0 < t^103),
    div_eq_mul_one_div,show 1/t^103 = (1/t)^103 by rw [div_pow,one_pow],← pow_add]
  exact pow_le_pow_of_le_one b c (by omega)

theorem joint_price {Ω : Type*} [Fintype Ω] (μ : Law Ω) (good : Ω → Prop) (O H : Ω → Finset X)
    {t : ℝ} (h : 2 ≤ t)
    (d : ∀ U, Sparse G B 2 U →
      μ.prob (fun w => good w ∧ U ⊆ O w) ≤ (2*(1/t^104))^(U.card-1))
    (f : ∀ U, Sparse G B 2 U →
      μ.prob (fun w => U ⊆ H w) ≤ ((1/t)^1000)^U.card)
    (T : Finset X) (s : Sparse G B 2 T) :
    μ.prob (fun w => good w ∧ T ⊆ O w ∪ H w) ≤ t^103 * ((1/t)^90)^T.card := by
  have a : 0 < t := by linarith
  let E := fun (U : Finset X) (w : Ω) => (good w ∧ T \ U ⊆ O w) ∧ U ⊆ H w
  have m (U) (b : U ∈ T.powerset) : μ.prob (E U) ≤ t^103 * ((1/t)^91)^T.card := by
    have v := mem_powerset.mp b
    apply le_trans _ (prices h (card_sdiff_add_card_eq_card v))
    exact le_min ((μ.prob_mono fun _ g => g.1).trans (d _ (sparse_part s sdiff_subset)))
      ((μ.prob_mono fun _ g => g.2).trans (f _ (sparse_part s v)))
  apply le_trans _ ((sum_le_sum m).trans ?_)
  · apply μ.prob_le_sum _ E
    rintro w ⟨b,u⟩
    refine ⟨T ∩ H w,mem_powerset.mpr inter_subset_left,⟨b,?_⟩,inter_subset_right⟩
    intro x hx
    obtain ⟨v,k⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (u v)).resolve_right (fun g => k (mem_inter.mpr ⟨v,g⟩))
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm,
    ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_succ (1/t) 90,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one a).mpr h)

end Alarm
end Gap

end PD3
