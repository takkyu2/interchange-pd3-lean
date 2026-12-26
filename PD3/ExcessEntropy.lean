module

public import PD3.CutTrace

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P Q : Finset S}
namespace Damped
variable {A U V Z : Finset S} {r M : ℝ} {x y : S}

/-- Subtract the transported linear part of the entropy. A stopped row
outside the target now costs only the small uniform remainder. -/
def excess (c : Wiring S G) (p : G → Law Bool) (P A Z : Finset S) (r M : ℝ) (x : S) :=
  outputEntropy c p P A Z r x - (∑ z ∈ Z, landed c p P A r x z) * Real.log M

variable (h : Grounded c p P) (a : 0 ≤ r) (m : 1 ≤ M)
include h a

include m in
theorem excess_le (A Z : Finset S) (x : S) :
    excess c p P A Z r M x ≤ Z.card / M := by
  rw [excess,sub_le_iff_le_add',outputEntropy]
  refine (sum_le_sum (s := Z) fun z _ => info_bound (landed_nonneg h a A x z) m).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem excess_stop (A Z : Finset S) (b : x ∈ P) :
    excess c p P A Z r M x = -(if x ∈ Z then Real.log M else 0) := by
  simp [excess,output_zero h a A Z b,at_stop h a _ _ b,ind,eq_comm (a := x),ite_mul]

theorem excess_interior (A Z : Finset S) (b : x ∉ P) :
    (joint p).E (fun w => variation c p P A Z r x (c.perm w x) ^ 2) ≤
      4 * (excess c p P A Z r M x +
        (if x ∈ A then r*excess c p P A Z r M x else 0) -
        transition c p (excess c p P A Z r M) x) := by
  refine (variation_row h a A Z b).trans_eq ?_
  have e := sum_congr (s₁ := Z) rfl (fun z _ => transport h a A z b)
  simp only [transition,← Law.sum] at e
  by_cases t : x ∈ A <;>
    simp only [excess,transition,Law.sub,Law.mul_const,e,t,↓reduceIte,
      sum_add_distrib,← mul_sum,sum_const_zero] <;> ring


include m in
theorem excess_row (A Z : Finset S) (e : U ⊆ P) (g : sealed c p U) (x : S) :
    (joint p).E (fun w => spread c p P A Z r x (c.perm w x) ^ 2) ≤
      4 * (excess c p P A Z r M x - transition c p (excess c p P A Z r M) x +
        (if x ∈ A then r*(Z.card/M) else 0) +
        (if x ∈ P \ U then Z.card/M else 0) +
        (if x ∈ Z then Real.log M else 0)) := by
  have y : 0 ≤ Real.log M := Real.log_nonneg m
  have t₀ : 0 < M := zero_lt_one.trans_le m
  have d : 0 ≤ (if x ∈ A then r*(Z.card/M) else 0) := by split <;> positivity
  have j : 0 ≤ (if x ∈ Z then Real.log M else 0) := by split <;> first | assumption | exact le_rfl
  by_cases b : x ∈ P
  · have w : transition c p (excess c p P A Z r M) x ≤
        (if x ∈ P \ U then Z.card/M else 0) := by
      by_cases k : x ∈ U
      · rw [ite_eq_right (show x ∉ P \ U from fun s => (mem_sdiff.mp s).2 k)]
        apply le_trans _ ((joint p).const 0).le
        apply (joint p).mono_on
        intro v hv
        rw [excess_stop h a A Z (e (g v hv x k))]
        split <;> linarith only [y]
      rw [ite_eq_left (mem_sdiff.mpr ⟨b,k⟩)]
      exact ((joint p).mono (g := fun _ => Z.card/M)
        (fun _ => excess_le h a m A Z _)).trans_eq ((joint p).const _)
    simp only [spread,b,↓reduceIte,zero_pow (by decide : 2 ≠ 0),Law.const,excess_stop h a _ _ b]
    linarith only [w,d]
  have u : x ∉ P \ U := fun k => b (mem_sdiff.mp k).1
  simp only [spread,b,u,↓reduceIte,add_zero]
  refine (excess_interior h a A Z (M := M) b).trans ?_
  have t := mul_le_mul_of_nonneg_left (excess_le h a m A Z x) a
  by_cases v : x ∈ A <;> simp only [v,↓reduceIte] <;> linarith only [j,t]

include m in
theorem excess_energy (A Z : Finset S) (e : U ⊆ P) (g : sealed c p U)
    (b : r*A.card + (↑(P \ U).card:ℝ) ≤ M) :
    freshEnergy c p (spread c p P A Z r) ≤
      4 * (Z.card * (Real.log M + 1)) := by
  refine (sum_le_sum fun x _ => excess_row h a m A Z e g x).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,
    doubly,sub_self,zero_add]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have z : 0 < M := zero_lt_one.trans_le m
  have j := mul_le_mul_of_nonneg_right b (show 0 ≤ Z.card/M by positivity)
  rw [mul_div_cancel₀ _ z.ne'] at j
  linarith only [j]

end Damped
end Current

end PD3
