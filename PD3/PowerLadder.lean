module

public import PD3.PowerDepth

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S : Type} [DecidableEq S] {B U R : Finset S} {F : Finset S → ℝ}
  {K l : ℝ}

/-- Average backwards over the extra pins outside a prescribed base.
No distribution of pin counts is needed. -/
theorem peeling (p : 0 ≤ K)
    (k : ∀ V ⊆ B, ∀ A ⊆ V, (∑ x ∈ A, (F (V.erase x)-F V)) ≤ K)
    (g : U ⊆ B) (s : R ⊆ U) :
    F R - F U ≤ deletionDepth (U \ R).card * K := by
  generalize h : (U \ R).card = n
  induction n generalizing U with
  | zero =>
    have u := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
    rw [Subset.antisymm s u,sub_self,depth_zero,zero_mul]
  | succ n ih =>
    have v (x) (hx : x ∈ U \ R) :
        F R - F U - deletionDepth n*K ≤ F (U.erase x) - F U := by
      have a : R ⊆ U.erase x :=
        fun z hz => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ hz),s hz⟩
      have m := ih ((erase_subset x U).trans g) a
        (by rw [erase_sdiff_comm,card_erase_of_mem hx,h,Nat.succ_sub_one])
      linarith only [m]
    have y := (sum_le_sum v).trans (k U g _ sdiff_subset)
    rw [sum_const,nsmul_eq_mul,h,Nat.cast_add,Nat.cast_one] at y
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
    linarith only [y,mul_le_mul_of_nonneg_right (depth_step n) p]

theorem all_pins (p : 0 ≤ K)
    (k : ∀ V ⊆ B, ∀ A ⊆ V, (∑ x ∈ A, l * (F (V.erase x)-F V)) ≤ K) (s : R ⊆ B) :
    l * (F R - F B) ≤ deletionDepth B.card * K := by
  rw [mul_sub]
  refine (peeling (F := fun U => l*F U) p ?_ subset_rfl s).trans
    (mul_le_mul_of_nonneg_right (depth_mono (card_le_card sdiff_subset)) p)
  intro V v A a
  simp only [← mul_sub]
  exact k V v A a

end Current.Moment

end PD3
