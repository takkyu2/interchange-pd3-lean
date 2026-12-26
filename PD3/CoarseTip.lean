module

public import PD3.CoarseKernel
public import PD3.InsertPin
public import PD3.ReadShape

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

theorem after_outside (h : π.support ≤ B) (k : ℕ) (u : k ≤ lag σ B i) :
    (π*σ)^[k] i = σ^[k] i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply',mul_apply,ih (by omega)]
    apply Perm.notMem_support.mp
    intro t
    apply before_lag (π := σ) (x := i) (P := B) (show k < lag σ B i from u)
    rw [← iterate_succ_apply,iterate_succ_apply']
    exact h t

theorem tip_action (h : π.support ≤ B) (u : i ∈ B) :
    tip (π*σ) B i = π (tip σ B i) := by
  have g : lag (π*σ) B i = lag σ B i := by
    apply le_antisymm
    · apply lag_le
      rw [← iterate_succ_apply,iterate_succ_apply',mul_apply,after_outside h _ le_rfl]
      apply (isInvariant_of_support_le h _).mpr
      rw [← iterate_succ_apply' σ,iterate_succ_apply]
      exact (pin_live σ u).mem
    rw [no_pin u]
    exact fun k e => by
      rw [after_outside h _ e]
      exact (no_pin u).mp (le_refl (lag σ B i)) k e
  rw [Current.tip,g,← iterate_succ_apply,iterate_succ_apply',mul_apply,after_outside h _ le_rfl,
    Current.tip,← iterate_succ_apply,iterate_succ_apply']

theorem single_equal (h : B ⊆ S) (u : i ∈ B) (v : a ∈ B) (w : b ∈ B) :
    (shuffle S).prob (fun σ => tip σ B i = a) =
    (shuffle S).prob (fun σ => tip σ B i = b) := by
  have e := swap_inside v w
  unfold Law.prob
  rw [← stable_mean S _ (e.trans h)]
  refine Law.congr _ fun σ => ?_
  dsimp only
  rw [tip_action e u,Equiv.swap_apply_eq_iff,Equiv.swap_apply_left]

theorem single_tip (h : B ⊆ S) (u : i ∈ B) (v : a ∈ B) :
    (shuffle S).prob (fun σ => tip σ B i = a) = 1/B.card := by
  have y (σ : Perm I) : ∑ b ∈ B, ind (tip σ B i = b) = 1 := by
    simpa using sum_ind_entry (tip_pin (pin_live σ u)) (fun _ => 1)
  have g := congrArg (shuffle S).E (funext y)
  rw [Law.sum,Law.const] at g
  change ∑ b ∈ B, (shuffle S).prob (fun σ => tip σ B i = b) = _ at g
  rw [sum_congr rfl (fun b hb => single_equal h u hb v),sum_const,nsmul_eq_mul] at g
  rw [eq_div_iff (by exact_mod_cast (card_pos.mpr ⟨i,u⟩).ne' :
    (B.card:ℝ) ≠ 0),mul_comm]
  exact g

def duo (B : Finset I) (i j a b : I) (σ : Perm I) :=
  ind (tip σ B i = a) * ind (tip σ B j = b)

theorem pair_equal (h : B ⊆ S) (hi : i ∈ B) (hj : j ∈ B)
    (hb : b ∈ B.erase a) (hy : y ∈ B.erase a) :
    (shuffle S).E (duo B i j a b) = (shuffle S).E (duo B i j a y) := by
  obtain ⟨e,v⟩ := mem_erase.mp hb
  obtain ⟨f,w⟩ := mem_erase.mp hy
  have d := swap_inside v w
  rw [← stable_mean S _ (d.trans h)]
  apply Law.congr
  intro σ
  rw [duo,duo,tip_action d hi,tip_action d hj,Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_of_ne_of_ne e.symm f.symm,Equiv.swap_apply_eq_iff,Equiv.swap_apply_left]

theorem pair_tip (h : B ⊆ S) (hi : i ∈ B) (hj : j ∈ B) (d : i ≠ j) (ha : a ∈ B)
    (hb : b ∈ B.erase a) :
    (shuffle S).E (duo B i j a b) = (1/B.card)/(B.erase a).card := by
  have y (σ : Perm I) : ∑ x ∈ B.erase a, duo B i j a x σ = ind (tip σ B i = a) := by
    by_cases r : tip σ B i = a
    · have v : tip σ B j ∈ B.erase a := mem_erase.mpr
        ⟨fun u => d (tip_inj hi hj (r.trans u.symm)),tip_pin (pin_live σ hj)⟩
      simp only [duo,ind_true r,one_mul]
      simpa using sum_ind_entry v (fun _ => 1)
    simp only [duo,ind_false r,zero_mul,sum_const_zero]
  have g := congrArg (shuffle S).E (funext y)
  rw [Law.sum,sum_congr rfl (fun _ hx => pair_equal h hi hj hx hb),sum_const,nsmul_eq_mul] at g
  rw [eq_div_iff (by exact_mod_cast (card_pos.mpr ⟨b,hb⟩).ne' :
    ((B.erase a).card:ℝ) ≠ 0),mul_comm]
  exact g.trans (single_tip h hi ha)

end Coarse
end Marks

end PD3
