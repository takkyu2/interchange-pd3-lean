module

public import PD3.WitnessDepth

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Canopy

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J i j k r R H L : ℕ} (C : Chart 3 N G)

variable {Ω : Type} [Fintype Ω] (μ : Law Ω) (O : Ω → Finset X) {p D : ℝ}

theorem witness_count (b : 0 < B) (r : 0 < R) (j : ℕ) (v : Coord 3) :
    (C.witnesses B j v).card ≤ (priceFactor B * R^3)^(2^j) := by
  refine (C.count_le B (by decide) j v).trans (Nat.pow_le_pow_left ?_ _)
  refine le_trans ?_ (Nat.le_mul_of_pos_right (priceFactor B) (pow_pos r 3))
  unfold priceFactor
  refine le_trans ?_ (Nat.le_mul_of_pos_left (rawFactor B) (Nat.succ_pos _))
  unfold rawFactor
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (part_pos _) (pow_pos b 3))

def depthCost (B R N j : ℕ) (D : ℝ) :=
  (((N:ℝ)^3) + (2*(reachBound B R N:ℝ)+1)^3) * (D*(1/2:ℝ)^(2^j))

theorem one_depth
    (d : 0 ≤ D) (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (price : ∀ U, Sparse G B 2 U → U.card = 6*2^j → μ.prob (fun o => U ⊆ O o) ≤ D*p^U.card)
    (S : Finset (Finset X)) (a : S.card ≤ (priceFactor B * R^3)^(2^j))
    (k : ∀ U ∈ S, U.card = 6*2^j ∧ Sparse G B 2 U) :
    μ.prob (fun o => ∃ U ∈ S, U ⊆ O o) ≤ D*(1/2:ℝ)^(2^j) := by
  refine (μ.prob_le_sum S (fun U o => U ⊆ O o) (fun _ h => h)).trans ?_
  refine le_trans (b := ∑ _ ∈ S, D*p^(6*2^j)) ?_ ?_
  · exact sum_le_sum fun U h => (price U (k U h).2 (k U h).1).trans_eq (by rw [(k U h).1])
  rw [sum_const,nsmul_eq_mul,pow_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ d
  have e : 0 ≤ (priceFactor B:ℝ) * (R:ℝ)^3 * p^6 := by positivity
  refine le_trans ?_ (pow_le_pow_left₀ e w _)
  rw [mul_pow (↑(priceFactor B) * (R:ℝ)^3)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast a

theorem depth_risk (g : RangeOK B N J) (v : 0 < R) (hj : j ≤ J)
    (d : 0 ≤ D) (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (price : ∀ U, Sparse G B 2 U → U.card = 6*2^j → μ.prob (fun o => U ⊆ O o) ≤ D*p^U.card) :
    μ.prob (fun o => ¬Frequent G (width B R j) (width B R j) (blocked C B J R (O o))) ≤
      depthCost B R N j D := by
  let W := cube (0 : Coord 3) (reachBound B R N)
  let c := D*(1/2:ℝ)^(2^j)
  have b : 0 < B := by linarith [g.base]
  have k : μ.prob (fun o => ∃ x, ∃ U ∈ catalog C B R j x, U ⊆ O o) ≤ ∑ _ : X, c := by
    refine (μ.prob_le_sum univ (fun x o => ∃ U ∈ catalog C B R j x, U ⊆ O o)
      (fun _ ⟨x,h⟩ => ⟨x,mem_univ _,h⟩)).trans (sum_le_sum fun x _ => ?_)
    exact one_depth μ O d w price _
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (catalog_count C b v j x))
      (fun U h => ⟨(catalog_shape C h).1,(catalog_shape C h).2.1⟩)
  have l : μ.prob (fun o => ∃ u ∈ W, ∃ U ∈ C.witnesses B j u, U ⊆ O o) ≤ ∑ _ ∈ W, c := by
    refine (μ.prob_le_sum W (fun u o => ∃ U ∈ C.witnesses B j u, U ⊆ O o)
      (fun _ h => h)).trans (sum_le_sum fun u _ => ?_)
    exact one_depth μ O d w price _ (witness_count C b v j u)
      (fun _ h => (Chart.witness_shape g hj h).2)
  refine (Fine.prob_or μ k l (fun _ h => certificate C g hj v h)).trans_eq ?_
  simp only [W,sum_const,nsmul_eq_mul,card_univ,C.volume,cube_card,Nat.cast_pow,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,depthCost,add_mul,c]

end Canopy
end Gap

end PD3
