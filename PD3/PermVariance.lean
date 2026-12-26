module

public import PD3.PermSum

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Stein
open Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
  {c : I → I → ℝ} {R t v : ℝ}

theorem single (i : I) (v : I → ℝ) :
    (Fintype.card I:ℝ) * (draw I).E (fun σ => v (σ i)) = ∑ j, v j := by
  have e (j : I) : (draw I).E (fun σ => v (σ i)) = (draw I).E (fun σ => v (σ j)) := by
    simpa only [Perm.mul_apply,swap_apply_right] using right (swap i j) (fun σ => v (σ j))
  calc
    _ = ∑ _ : I, (draw I).E (fun σ => v (σ i)) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ j, (draw I).E (fun σ => v (σ j)) := sum_congr rfl (fun j _ => e j)
    _ = _ := by simp only [← Law.sum,Equiv.sum_comp,Law.const]

theorem two (u v : I → ℝ) (h : ∑ k, v k = 0) (e : i ≠ j) :
    ((Fintype.card I:ℝ)-1) * (draw I).E (fun σ => u (σ i) * v (σ j)) =
      -(draw I).E (fun σ => u (σ i) * v (σ i)) := by
  let F k := (draw I).E (fun σ => u (σ i) * v (σ k))
  have a (k : I) (d : i ≠ k) : F j = F k := by
    simpa only [F,Perm.mul_apply,swap_apply_of_ne_of_ne e d,swap_apply_right] using
      right (swap j k) (fun σ => u (σ i) * v (σ k))
  have b : ∑ k, F k = 0 := by
    simp only [F,← Law.sum,← mul_sum,Equiv.sum_comp,h,mul_zero,Law.const]
  rw [← sum_erase_add _ _ (mem_univ i),sum_congr (s₂ := univ.erase i) (g := fun _ => F j)
    rfl (fun k hk => (a k (mem_erase.mp hk).1.symm).symm),sum_const,card_erase_of_mem
      (mem_univ i),card_univ,nsmul_eq_mul,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩),
    Nat.cast_one] at b
  exact eq_neg_of_add_eq_zero_left b

def row0 (c : I → I → ℝ) := ∀ i, ∑ j, c i j = 0
def col0 (c : I → I → ℝ) := ∀ j, ∑ i, c i j = 0

theorem row_score (a : row0 c) (b : col0 c) (i : I) :
    ((Fintype.card I:ℝ)-1) * (draw I).E (fun σ => c i (σ i) * score c σ) =
      ∑ j, c i j ^ 2 := by
  have e (j : I) :
      ((Fintype.card I:ℝ)-1) * (draw I).E (fun σ => c i (σ i) * c j (σ j)) =
        (if i = j then ∑ k, c i k ^ 2 else 0) -
        (draw I).E (fun σ => c i (σ i) * c j (σ i)) := by
    by_cases d : i = j
    · subst j
      rw [ite_eq_left rfl,← single i (fun k => c i k ^ 2)]
      simp only [pow_two,sub_mul,one_mul]
    rw [ite_eq_right d,zero_sub]
    exact two (c i) (c j) (a j) d
  unfold col0 at b
  simp only [score,mul_sum,Law.sum]
  simp only [e,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← Law.sum,← mul_sum,b,mul_zero,
    Law.const,sub_zero]

theorem second_formula (a : row0 c) (b : col0 c) :
    ((Fintype.card I:ℝ)-1) * second c = ∑ i, ∑ j, c i j ^ 2 := by
  simp_rw [← row_score a b]
  rw [← mul_sum,← Law.sum]
  congr 1
  apply Law.congr
  intro σ
  rw [pow_two,← sum_mul]
  rfl

end Stein

end PD3
