module

public import PD3.PortRadius

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}

variable {Y : Type} [Fintype Y] (μ : Law Y) (O₀ : Y → Finset X) {p A : ℝ}

def allowance (A : ℝ) := 1 + ∑' i : ℕ, A^(i+1) * (1/2:ℝ)^(2^i)

theorem allowance_pos (a : 0 ≤ A) : 0 < allowance A :=
  add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun _ => by positivity)

theorem allowance_sum (a : 0 ≤ A) :
    Summable (fun i : ℕ => A^(i+1) * (1/2:ℝ)^(2^i)) := by
  have y : Tendsto (fun i : ℕ => A*(1/2:ℝ)^(2^i)) atTop (𝓝 0) := by
    simpa only [mul_zero,comp_apply] using!
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))).const_mul A
  refine summable_of_ratio_norm_eventually_le (by norm_num : (1/2:ℝ) < 1) ?_
  filter_upwards [y.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i e
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ A^(i+1+1)*(1/2:ℝ)^(2^(i+1))),
    abs_of_nonneg (by positivity : 0 ≤ A^(i+1)*(1/2:ℝ)^(2^i))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (by positivity))
  rw [pow_succ A,pow_succ (2:ℕ),pow_mul]
  exact le_of_eq (by ring)

def totalTax (B J R : ℕ) (O : Finset X) (A : ℝ) := ∑ x, tax C B J R O x A

theorem total_nn (a : 0 ≤ A) : 0 ≤ totalTax C B J R O A :=
  sum_nonneg fun _ _ => zero_le_one.trans (tax_one C a)

theorem total_mean (b : 0 < B) (r : 0 < R) (a : 0 ≤ A)
    (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (price : ∀ U, Sparse G B 2 U → U.card ≤ 6*2^J →
      μ.prob (fun o => U ⊆ O₀ o) ≤ p^U.card) :
    (μ.E fun o => totalTax C B J R (O₀ o) A) ≤ vol X * allowance A := by
  unfold totalTax
  rw [Law.sum]
  refine le_trans (b := ∑ _ : X, allowance A) (sum_le_sum fun x _ => ?_) ?_
  · exact (tax_mean C μ O₀ b r a w price x).trans
      (add_le_add le_rfl ((allowance_sum a).sum_le_tsum _ fun _ _ => by positivity))
  rw [sum_const,nsmul_eq_mul,card_univ,vol]


def covered (B J R j : ℕ) (O : Finset X) :=
  clearAbove C B J R j O ∧ ∀ x, ∃ y, port C B J R (width B R j) O x y

theorem uncovered (g : RangeOK B N J) (v : 0 < R) (hj : j ≤ J)
    (h : 4 * width B R j < N) (t : ¬ covered C B J R j O) :
    (∃ x, ∃ U ∈ catalog C B R j x, U ⊆ O) ∨
    (∃ u ∈ cube (0 : Coord 3) (reachBound B R N), ∃ U ∈ C.witnesses B j u, U ⊆ O) := by
  by_cases a : clearAbove C B J R j O
  · exact certificate C g hj v fun f => t ⟨a,port_exists C g h f⟩
  unfold clearAbove at a
  push Not at a
  obtain ⟨i,hi,x,q,m⟩ := a
  exact .inr (descend_shadow C g m.le hi q)

theorem covered_risk (g : RangeOK B N J) (v : 0 < R) (hj : j ≤ J)
    (n : 4 * width B R j < N) (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (z : ∀ U, Sparse G B 2 U → U.card ≤ 6*2^j →
      μ.prob (fun o => U ⊆ O₀ o) ≤ p^U.card) :
    μ.prob (fun o => ¬covered C B J R j (O₀ o)) ≤ depthCost B R N j 1 := by
  have price (U : Finset X) (u : Sparse G B 2 U) (t : U.card = 6*2^j) :
      μ.prob (fun o => U ⊆ O₀ o) ≤ 1*p^U.card := by simpa only [one_mul] using z U u t.le
  let W := cube (0 : Coord 3) (reachBound B R N)
  let c := 1*(1/2:ℝ)^(2^j)
  have b : 0 < B := by linarith [g.base]
  have k : μ.prob (fun o => ∃ x, ∃ U ∈ catalog C B R j x, U ⊆ O₀ o) ≤ ∑ _ : X, c := by
    refine (μ.prob_le_sum univ (fun x o => ∃ U ∈ catalog C B R j x, U ⊆ O₀ o)
      (fun _ ⟨x,h⟩ => ⟨x,mem_univ _,h⟩)).trans (sum_le_sum fun x _ => ?_)
    exact one_depth μ O₀ zero_le_one w price _
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (catalog_count C b v j x))
      (fun U h => ⟨(catalog_shape C h).1,(catalog_shape C h).2.1⟩)
  have l : μ.prob (fun o => ∃ u ∈ W, ∃ U ∈ C.witnesses B j u, U ⊆ O₀ o) ≤ ∑ _ ∈ W, c := by
    refine (μ.prob_le_sum W (fun u o => ∃ U ∈ C.witnesses B j u, U ⊆ O₀ o)
      (fun _ h => h)).trans (sum_le_sum fun u _ => ?_)
    exact one_depth μ O₀ zero_le_one w price _ (witness_count C b v j u)
      (fun _ h => (Chart.witness_shape g hj h).2)
  refine (Fine.prob_or μ k l (fun _ h => uncovered C g v hj n h)).trans_eq ?_
  simp only [W,sum_const,nsmul_eq_mul,card_univ,C.volume,cube_card,Nat.cast_pow,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,depthCost,add_mul,c]

end Conduct
end Gap

end PD3
