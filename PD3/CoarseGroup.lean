module

public import PD3.CoarseLost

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

def groupError (B : Finset I) : Kernel I :=
  fun σ i j => if i = j then -ind (arrival σ B i = none)
    else ind (arrival σ B i = arrival σ B j ∧ arrival σ B i ≠ none)

theorem group_stable (S B : Finset I) : Coherent (S \ B) (groupError B) := by
  refine ⟨?_,fun τ h _ _ _ => by simp only [groupError,stable_arrival h,Equiv.apply_eq_iff_eq]⟩
  intro σ i j
  by_cases e : i = j
  · rw [e]
  rw [groupError,groupError,ite_eq_right e,ite_eq_right (Ne.symm e)]
  exact congrArg ind (propext (by grind))

theorem group_cap (h : B ⊆ S) : Cap S (S \ B) (groupError B) (4/((B.card:ℝ)+1)) 0 := by
  constructor
  · intro i u j v a _ b _ d k
    simp only [covariance,groupError,ite_eq_right d,ite_eq_right k]
    rw [abs_of_nonneg (Law.nonneg_E _ fun _ => mul_nonneg (ind_mem _).1 (ind_mem _).1)]
    refine le_trans (Law.mono _ fun σ => ?_) (same_group h u v d)
    refine (mul_le_of_le_one_right (ind_mem _).1 (ind_mem _).2).trans ?_
    by_cases e : arrival σ B i = arrival σ B j
    · rw [ind_true e]
      exact (ind_mem _).2
    simp [e,ind]
  intro i u j _
  simp only [covariance,groupError,ite_true,neg_mul_neg,zero_mul,add_zero]
  obtain ⟨r,l⟩ := mem_sdiff.mp u
  refine le_trans (Law.mono _ fun _ => mul_le_of_le_one_right (ind_mem _).1 (ind_mem _).2)
    ((missing h r l).le.trans ?_)
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

omit [Fintype I] in
theorem arrived (a : arrival σ B i = some j) : j ∈ B := by
  by_cases e : i ∈ B
  · rw [arrival,ite_eq_left e,Option.some.injEq] at a
    rwa [← a]
  have v : Live σ B i := by
    by_contra h
    rw [arrival,ite_eq_right e,exit_none.mpr h] at a
    contradiction
  rw [arrival,ite_eq_right e,exit_tip v,Option.some.injEq] at a
  exact a ▸ tip_pin v

omit [Fintype I] in
theorem one_group (B : Finset I) (σ : Perm I) (i j : I) :
    (∑ a ∈ B, ind (arrival σ B i = some a) * ind (arrival σ B j = some a)) =
      groupError B σ i j + ind (i = j) := by
  cases e : arrival σ B i with
  | none =>
    by_cases d : i = j
    · subst j
      simp [groupError,e,ind]
    simp [groupError,d,e,ind]
  | some x =>
    simp only [Option.some.injEq]
    rw [sum_ind_entry (arrived e)]
    by_cases d : i = j
    · subst j
      simp [groupError,e,ind]
    simp [groupError,d,e,ind,eq_comm]

def collect (U B : Finset I) (f : I → ℝ) (σ : Perm I) (a : I) :=
  ∑ i ∈ U, ind (arrival σ B i = some a) * f i

omit [Fintype I] in
theorem grouping (U B : Finset I) (f : I → ℝ) (σ : Perm I) :
    Z B (collect U B f σ) - Z U f = tensor U f (groupError B) σ := by
  rw [sub_eq_iff_eq_add]
  unfold Z collect
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm,tensor,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,← sum_ind_entry hi (fun j => f i * f j),← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul,← one_group,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem group_moment (h : B ⊆ S) (f : I → ℝ) :
    (shuffle S).E (fun σ => (Z B (collect (S \ B) B f σ) - Z (S \ B) f)^2) ≤
      208/((B.card:ℝ)+1)*sizeSq (S \ B) f^2 := by
  simp only [grouping]
  refine (Coherent.bound (group_stable S B) sdiff_subset (by positivity) (group_cap h) f).trans_eq ?_
  ring

omit [Fintype I] in
theorem split_collect (h : B ⊆ S) (f : I → ℝ) (σ : Perm I) (a : I) (ha : a ∈ B) :
    collect S B f σ a = collect (S \ B) B f σ a + f a := by
  unfold collect
  rw [← sum_sdiff h]
  refine congrArg (_ + ·) ((sum_congr rfl ?_).trans (sum_ind_entry ha f))
  intro i hi
  rw [arrival,ite_eq_left hi,Option.some.injEq,show (i = a) ↔ (a = i) from eq_comm]

omit [Fintype I] in
theorem split_group (h : B ⊆ S) (f : I → ℝ) (σ : Perm I) :
    let g := collect (S \ B) B f σ
    Z B (collect S B f σ) - Z S f =
      Z B g - Z (S \ B) f + 2*(∑ i ∈ B, g i*f i) := by
  intro g
  have t : Z B (collect S B f σ) =
      Z B g + Z B f + 2*(∑ i ∈ B, g i*f i) := by
    simp only [Z,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [split_collect h _ _ _ hi]; unfold g; ring
  rw [t,← show Z (S \ B) f + Z B f = Z S f from sum_sdiff h]
  ring

omit [Fintype I] in
theorem total_collect (S B : Finset I) (f : I → ℝ) (σ : Perm I) :
    T B (collect S B f σ) = T S f - remain S B f σ := by
  rw [eq_sub_iff_add_eq]
  have m : remain S B f σ = ∑ i ∈ S, ind (arrival σ B i = none) * f i := by
    apply sum_subset sdiff_subset
    intro i hi e
    have k : i ∈ B := by by_contra v; exact e (mem_sdiff.mpr ⟨hi,v⟩)
    simp [arrival,k,ind]
  rw [T,T,m]
  unfold collect
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases e : arrival σ B i with
  | none => simp [ind]
  | some a =>
    simp only [Option.some.injEq,sum_ind_entry (arrived e) (fun _ => f i)]
    simp [ind]

theorem group_algebra {x y z t b w : ℝ} (h : 1 ≤ b)
    (j : t^2 ≤ x*y) (d : z^2 ≤ w^2) :
    (x-z+2*t)^2 ≤ 6*(x-z)^2 + 4/b*w^2 + 8*b*y^2 := by
  have k : 0 < b := by linarith
  have u : 2*z*y ≤ 1/b*w^2 + b*y^2 := by
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ k]
    linarith only [sq_nonneg (z-b*y),d]
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [u,j,sq_nonneg (x-z-2*t),sq_nonneg (x-z-y),
    mul_le_mul_of_nonneg_right h (sq_nonneg y)]

theorem distance (h : B ⊆ S) (f : I → ℝ) :
    (shuffle S).E (fun σ => (Z B (collect S B f σ) - Z S f)^2) ≤
      1252/((B.card:ℝ)+1)*sizeSq (S \ B) f^2 + 8*(B.card+1:ℝ)*Z B f^2 := by
  have v : Z (S \ B) f^2 ≤ sizeSq (S \ B) f^2 :=
    pow_le_pow_left₀ (Z_nn _ _) (le_add_of_nonneg_right (sq_nonneg _)) 2
  simp only [split_group h]
  refine le_trans (Law.mono _ fun σ => group_algebra
    (show 1 ≤ (B.card:ℝ)+1 from by simp)
    (sum_mul_sq_le_sq_mul_sq B (collect (S \ B) B f σ) f) v) ?_
  rw [Law.add,Law.add,Law.const_mul,Law.const,Law.const]
  have k := group_moment h f
  simp only [Z,div_eq_mul_inv] at *
  linarith only [k]

end Coarse
end Marks

end PD3
