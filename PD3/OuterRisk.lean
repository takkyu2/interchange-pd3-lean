module

public import PD3.OuterCount

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Canopy

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N B J j k r R : ℕ} (C : Chart 3 N G)


variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (good : Ω → Prop) (O : Ω → Finset X)
  {p D : ℝ}

theorem one_tree (b : 0 < B) (v : 0 < R) (_p₀ : 0 ≤ p) (d : 0 ≤ D)
    (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (price : ∀ U, Sparse G B 2 U →
      μ.prob (fun o => good o ∧ U ⊆ O o) ≤ D*p^U.card)
    (j : ℕ) (a : X) :
    μ.prob (fun o => good o ∧ ∃ U ∈ catalog C B R j a, U ⊆ O o) ≤
      D*(1/2:ℝ)^(2^j) := by
  refine (μ.prob_le_sum (catalog C B R j a) (fun U o => good o ∧ U ⊆ O o) ?_).trans ?_
  · rintro o ⟨g,U,h,e⟩
    exact ⟨U,h,g,e⟩
  refine le_trans (b := ∑ _ ∈ catalog C B R j a, D*p^(6*2^j)) ?_ ?_
  · apply sum_le_sum
    intro U h
    have v := catalog_shape C h
    exact (price _ v.2.1).trans_eq (by rw [v.1])
  rw [sum_const,nsmul_eq_mul,pow_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ d
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) w _)
  rw [mul_pow (↑(priceFactor B) * (R:ℝ)^3)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
    (catalog_count C b v j a))

def failureCost (X : Type) [Fintype X] (J j : ℕ) (D : ℝ) :=
  ((J:ℝ)+1) * (vol X * (D * (1/2:ℝ)^(2^j)))

theorem shadow_risk (g : RangeOK B N J) (v : 0 < R) (hj : j ≤ J) (e : width B R j ≤ r)
    (p₀ : 0 ≤ p) (d : 0 ≤ D) (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (price : ∀ U, Sparse G B 2 U →
      μ.prob (fun o => good o ∧ U ⊆ O o) ≤ D*p^U.card) (bad : Ω → X → Prop)
    (h : ∀ o, good o → ∀ x, bad o x → ∃ i ≤ J, shadow C B R i x (O o)) :
    μ.prob (fun o => good o ∧ ¬ Frequent G r (width B R j) (bad o)) ≤
      failureCost X J j D := by
  let E := fun i a o => good o ∧ ∃ U ∈ catalog C B R i a, U ⊆ O o
  have b : 0 < B := by linarith [g.base]
  have m (i : ℕ) (hi : i ∈ Icc j J) (a : X) :
      μ.prob (E i a) ≤ D * (1/2:ℝ)^(2^j) :=
    (one_tree C μ good O b v p₀ d w price i a).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
        (by norm_num) (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hi).1)) d)
  refine (μ.prob_le_sum (Icc j J) (fun i o => ∃ a, E i a o) ?_).trans ?_
  · rintro o ⟨go,f⟩
    obtain ⟨i,hi,a,U,hu,k⟩ := cover_failure C g v hj e (h _ go) f
    exact ⟨i,hi,a,go,U,hu,k⟩
  refine le_trans (b := ∑ _ ∈ Icc j J, ∑ _ : X, D*(1/2:ℝ)^(2^j)) ?_ ?_
  · refine sum_le_sum fun i hi => (μ.prob_le_sum univ (E i) ?_).trans
      (sum_le_sum fun a _ => m i hi a)
    rintro o ⟨a,r⟩
    exact ⟨a,mem_univ _,r⟩
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,Nat.card_Icc,
    failureCost,vol]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (J+1) j) (by positivity)

theorem outer_risk (g : RangeOK B N J) (v : 0 < R) (hj : j ≤ J) (e : width B R j ≤ r)
    (p₀ : 0 ≤ p) (d : 0 ≤ D) (w : priceFactor B * (R:ℝ)^3 * p^6 ≤ 1/2)
    (price : ∀ U, Sparse G B 2 U →
      μ.prob (fun o => good o ∧ U ⊆ O o) ≤ D*p^U.card) (bad : Ω → X → Prop)
    (h : ∀ o, good o → ∀ x, bad o x → ∃ i ≤ J, atom C B R i x (O o)) :
    μ.prob (fun o => good o ∧ ¬ Frequent G r (width B R j) (bad o)) ≤
      failureCost X J j D := by
  refine shadow_risk C μ good O g v hj e p₀ d w price bad ?_
  intro o go x hx
  obtain ⟨i,hi,s⟩ := h o go x hx
  exact ⟨i,hi,shadow_of_atom C s⟩

end Canopy
end Gap

end PD3
