module

public import PD3.Subtest
public import PD3.Soon

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route

section
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  [Nonempty X] (C : Schedule I X) (p : I → Law Bool)

theorem success_lower {N : ℝ} (hn : 0 ≤ N) (hv : N ≤ vol X)
    (T U : Finset X) (t : ℕ) (ht : (t:ℝ)*N ≤ vol X/2) :
    (joint p).prob (fun w => ∀ x ∈ U, soon (C.spatial w) T t x) * (1/2:ℝ)^U.card ≤
      C.circuit.wiring.success p (face C.circuit.first T) (face C.circuit.first U)
        (pinLaw X C.circuit.first N) := by
  rw [Wiring.success,pin_E]
  unfold Law.prob
  rw [← Law.mul_const,Law.swap (chooseSet ..)]
  apply Law.mono
  intro w
  by_cases h : ∀ x ∈ U, soon (C.spatial w) T t x
  · rw [ind_true h,one_mul]
    refine (prefix_price hn hv (C.spatial w) U t ht).trans ?_
    apply Law.prob_mono
    intro A ha z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact lag_spatial C w T A (h x hx) fun _ hk hc => disjoint_left.mp ha (prefix_mem hx hk) hc
  rw [ind_false h,zero_mul]
  exact (Law.prob_mem _ _).1

theorem soon_test (a : Levels) (sp : Finset X → Prop)
    (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : (C.circuit.deck p).OnePoint a sp)
    {N : ℝ} (hn : a.N₀ ≤ N) (hv : N ≤ vol X)
    (T : Finset X) (ht : sp T) (hk : Levels.count T.card a.δ ≤ N)
    (U : Finset X) (hu : U ⊆ T) (t : ℕ) (hc : (t:ℝ)*N ≤ vol X/2) :
    (joint p).prob (fun w => ∀ x ∈ U, soon (C.spatial w) T t x) ≤
      (a.δ * T.card / U.card) ^ U.card := by
  apply le_of_mul_le_mul_right _ (pow_pos (show (0:ℝ) < 1/2 by norm_num) U.card)
  rw [← mul_pow,show a.δ * T.card / U.card * (1/2) = a.δ/2 * T.card / U.card by ring]
  exact (success_lower C p (a.N_pos.le.trans hn) hv T U t hc).trans
    ((C.circuit.deck p).sparse_subtest a sp size few one hn hv T ht hk U hu)

def nearCount (π : X → X) (T : Finset X) (t : ℕ) := (T.filter (soon π T t)).card

theorem near_test (a : Levels) (sp : Finset X → Prop)
    (size : ∀ T, sp T → 2 * Levels.count T.card a.δ ≤ vol X)
    (few : FewExceptions a sp) (one : (C.circuit.deck p).OnePoint a sp)
    {N : ℝ} (hn : a.N₀ ≤ N) (hv : N ≤ vol X)
    (T : Finset X) (ht : sp T) (hk : Levels.count T.card a.δ ≤ N)
    (b t : ℕ) (hc : (t:ℝ)*N ≤ vol X/2) :
    (joint p).prob (fun w => b ≤ nearCount (C.spatial w) T t) ≤
      (T.card.choose b:ℝ) * (a.δ * T.card / b) ^ b := by
  refine ((joint p).prob_le_sum (powersetCard b T)
    (fun U w => ∀ x ∈ U, soon (C.spatial w) T t x) ?_).trans ?_
  · intro w hw
    obtain ⟨U,hs,he⟩ := exists_subset_card_eq hw
    exact ⟨U,mem_powersetCard.mpr ⟨hs.trans (filter_subset ..),he⟩,
      fun x hx => (mem_filter.mp (hs hx)).2⟩
  rw [← card_powersetCard,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun U hu => ?_
  obtain ⟨hs,e⟩ := mem_powersetCard.mp hu
  exact (soon_test C p a sp size few one hn hv T ht hk U hs t hc).trans_eq (by rw [e])
end

end PD3
