module

public import PD3.LongTrace

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace Damped

variable {A : Finset S} {r : ℝ}


/-- Maximum principle in the positive excursion containing the starting point.
It applies to subharmonic, possibly discounted functions. -/
theorem ascent (h : Grounded c p P) (u : S → ℝ) {x : S} (b : 0 < u x)
    (y : S) (v : ∀ z ∈ P, u z ≤ 0)
    (e : ∀ z ∉ P, z ≠ y → 0 < u z → u z ≤ transition c p u z) :
    Relation.ReflTransGen (highStep c p P u (u x)) x y := by
  let R := Relation.ReflTransGen (highStep c p P u (u x)) x
  let U := univ.filter R
  have q : x ∈ U := mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩
  obtain ⟨z,hz,k⟩ := exists_max_image U u ⟨x,q⟩
  have l := k _ q
  let W := U.filter fun t => u t = u z
  have f : W.Nonempty := ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  by_contra n
  have free {t : S} (a : t ∈ W) : t ∉ P := by
    intro d
    have p := v t d
    rw [(mem_filter.mp a).2] at p
    exact (b.trans_le l).not_ge p
  apply f.ne_empty
  refine h W (disjoint_right.mpr fun _ a => free a) fun w hw => ?_
  have step (t : S) (a : t ∈ W) : c.perm w t ∈ W := by
    obtain ⟨b₁,b₂⟩ := mem_filter.mp a
    have q₁ := (mem_filter.mp b₁).2
    have d (v) (hv : 0 < (joint p).mass v) (r : u x ≤ u (c.perm v t)) : c.perm v t ∈ U :=
      mem_filter.mpr ⟨mem_univ _,q₁.tail ⟨free a,r,v,hv,rfl⟩⟩
    have r (v) (hv : 0 < (joint p).mass v) : u (c.perm v t) ≤ u t := by
      rw [b₂]
      rcases le_total (u (c.perm v t)) (u x) with p|p
      · exact p.trans l
      exact k _ (d v hv p)
    have a₁ := e t (free a) (fun eq => n (eq ▸ q₁)) (b.trans_le (l.trans_eq b₂.symm))
    have a₂ : transition c p u t ≤ u t := ((joint p).mono_on r).trans_eq ((joint p).const _)
    have g := (level_propagate (c := c) (p := p) (a₁.antisymm a₂) r w hw).trans b₂
    exact mem_filter.mpr ⟨d w hw (l.trans_eq g.symm),g⟩
  have t := eq_of_subset_of_card_le (image_subset_iff.mpr step)
    (card_image_of_injective _ (c.perm w).injective).ge
  intro z
  refine ⟨fun a => ?_,step z⟩
  rw [← t] at a
  obtain ⟨u,v,d⟩ := mem_image.mp a
  exact (c.perm w).injective d ▸ v

variable (h : Grounded c p P) (a : 0 ≤ r)
include h a

theorem nonneg (A : Finset S) (x y : S) : 0 ≤ kernel c p P A r x y := by
  let u := fun z => kernel c p P A r z y
  let v := fun z => min 0 (u z)
  have b (z) (k : z ∈ P) : v z = 0 := by simp [v,u,boundary h a A y k]
  have d (z) : v z * (u z - transition c p u z) ≤ 0 := by
    by_cases k : z ∈ P
    · rw [b z k,zero_mul]
    by_cases t : 0 ≤ u z
    · simp [v,t]
    have f : 0 ≤ u z - transition c p u z := by
      have q := poisson h a A y k
      change u z - transition c p u z + (if z ∈ A then r*u z else 0) = ind (z = y) at q
      have l : (if z ∈ A then r*u z else 0) ≤ 0 := by
        split
        · exact mul_nonpos_of_nonneg_of_nonpos a (le_of_not_ge t)
        exact le_rfl
      linarith [ (ind_mem (z = y)).1 ]
    exact mul_nonpos_of_nonpos_of_nonneg (min_le_left _ _) f
  have z : dissipation c p v = 0 :=
    le_antisymm ((truncate_cost c p u 0).trans (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) (sum_nonpos fun z _ => d z))) (work_nonneg ..)
  have t : v = 0 := by
    apply h.injective
    rw [map_zero]
    funext w
    by_cases i : w ∈ P
    · simp [operator,i,b w i]
    have f : transition c p v w = v w := ((joint p).congr_on
      fun _ e => dissipation_zero z e w).trans ((joint p).const _)
    simp [operator,i,f]
  exact (show (0:ℝ) = v x from (congrFun t x).symm).trans_le (min_le_right _ _)

theorem high (A : Finset S) {x y : S} (k : 0 < kernel c p P A r x y) :
    Relation.ReflTransGen (highStep c p P (fun z => kernel c p P A r z y)
      (kernel c p P A r x y)) x y := by
  refine ascent h (fun z => kernel c p P A r z y) k y (fun _ d => (boundary h a A y d).le) fun z b n d => ?_
  have t := poisson h a A y b
  rw [ind_false n] at t
  have e : 0 ≤ (if z ∈ A then r*kernel c p P A r z y else 0) := by
    split
    · exact mul_nonneg a d.le
    exact le_rfl
  linarith


theorem column_sum (A : Finset S) (y : S) :
    r * (∑ x ∈ A, kernel c p P A r x y) ≤ 1 := by
  let u := fun z => kernel c p P A r z y
  have v (x) : u x - transition c p u x +
      (if x ∈ A then r*u x else 0) ≤ ind (x = y) := by
    by_cases e : x ∈ P
    · have n : 0 ≤ transition c p u x := (joint p).nonneg_E fun _ => nonneg h a _ _ _
      rw [show u x = 0 from boundary h a A _ e]
      split <;> linarith [(ind_mem (x = y)).1]
    exact (poisson h a A _ e).le
  have k := sum_le_sum (s := univ) (fun x _ => v x)
  rw [show (∑ z, ind (z = y)) = 1 by
    rw [sum_eq_single y (fun _ _ n => ind_false n) (by simp),ind_true rfl]] at k
  simpa [sum_add_distrib,sum_sub_distrib,doubly,← sum_filter,← mul_sum,u] using k

theorem truncation (A : Finset S) (y : S) {t : ℝ} (b : 0 ≤ t) :
    dissipation c p (fun z => min t (kernel c p P A r z y)) ≤ 2*t := by
  let u := fun z => kernel c p P A r z y
  apply (truncate_cost c p u t).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have e (z) : min t (u z) * (u z - transition c p u z) ≤ t * ind (z = y) := by
    by_cases d : z ∈ P
    · rw [show u z = 0 from boundary h a A _ d,min_eq_right b,zero_mul]
      exact mul_nonneg b (ind_mem _).1
    have n : 0 ≤ u z := nonneg h a _ _ _
    have k : u z - transition c p u z ≤ ind (z = y) := by
      rw [← poisson h a A y d]
      exact le_add_of_nonneg_right (by split; exact mul_nonneg a n; exact le_rfl)
    exact mul_le_mul_of_nonneg_left k (le_min b n) |>.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (ind_mem _).1)
  exact (sum_le_sum (s := univ) (fun z _ => e z)).trans_eq (by simp [ind])

theorem dominates (A : Finset S) (x y : S) :
    kernel c p P A r x y ≤ entry c p P x y := by
  rw [← sub_nonneg,resolvent h a]
  apply mul_nonneg a
  apply sum_nonneg
  intro z _
  refine mul_nonneg ?_ (nonneg h a _ _ _)
  have e := resolvent h (le_refl (0:ℝ)) A x z
  rw [zero_mul,sub_eq_zero] at e
  rw [e]
  exact nonneg h le_rfl A x z


end Damped


end Current

end PD3
