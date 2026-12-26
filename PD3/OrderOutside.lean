module

public import PD3.OrderJoint

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Splice Two Ewens
namespace Marks
open Equiv.Perm
open Nat (factorial choose)
variable {I : Type} [Fintype I] [DecidableEq I] {i j a b : I} {S A : Finset I}
  {σ : Equiv.Perm I} {k t : ℕ} {P : Finset I}

def isolated (σ : Equiv.Perm I) (i j a b : I) :=
  Same σ i j ∧ ¬ Same σ i a ∧ ¬ Same σ i b

omit [Fintype I] in
theorem isolated_swap (p : isolated σ i j a b) :
    isolated (σ * Equiv.swap a b) i j a b := by
  have r (k : ℕ) : (σ * Equiv.swap a b : Equiv.Perm I)^[k] i = σ^[k] i := by
    induction k with
    | zero => rfl
    | succ k h =>
      rw [iterate_succ_apply',iterate_succ_apply' σ,h,mul_apply,
        Equiv.swap_apply_of_ne_of_ne (fun e => p.2.1 ⟨k,e⟩) (fun e => p.2.2 ⟨k,e⟩)]
  simpa only [isolated,Same,r] using p

omit [Fintype I] in
theorem isolated_iff (σ : Equiv.Perm I) (i j a b : I) :
    isolated (σ * Equiv.swap a b) i j a b ↔ isolated σ i j a b := by
  refine ⟨fun p => ?_,isolated_swap⟩
  simpa [mul_assoc] using isolated_swap p

theorem isolated_mean (ha : a ∈ S) (hb : b ∈ S) (i j : I) :
    2 * (shuffle S).E (fun σ => ind (isolated σ i j a b) * kernel σ a b) =
      (1 + ind (a = b)) * (shuffle S).E (fun σ => ind (isolated σ i j a b)) := by
  by_cases e : a = b
  · subst b
    have y (σ : Equiv.Perm I) : kernel σ a a = 1 := ind_true ⟨0,rfl⟩
    norm_num [y]
  have q : (Equiv.swap a b).support ≤ S := by
    rw [support_swap e]; exact insert_subset ha (singleton_subset_iff.mpr hb)
  have v := symmetric_mean S (fun σ => ind (isolated σ i j a b) * kernel σ a b) q
  simp only [isolated_iff,kernel_toggle _ e,mul_sub,mul_one,Law.sub] at v
  rw [ind_false e]
  linarith only [v]

theorem kernel_piece (σ : Equiv.Perm I) (i j a b : I) :
    kernel σ i j * kernel σ a b =
      ind (({i,j,a,b} : Finset I) ⊆ orbitIn univ σ i) +
      ind (isolated σ i j a b) * kernel σ a b := by
  have r (x : I) : x ∈ orbitIn univ σ i ↔ Same σ i x :=
    mem_filter.trans (and_iff_right (mem_univ x))
  have t : Same σ i i := ⟨0,rfl⟩
  simp only [insert_subset_iff,singleton_subset_iff,r,t,true_and,isolated,kernel]
  by_cases u : Same σ i j
  · by_cases v : Same σ a b
    · have q : Same σ i a ↔ Same σ i b := by
        rw [connected,connected]
        exact ⟨fun h => h.trans (connected.mp v),fun h => h.trans (connected.mp v).symm⟩
      by_cases h : Same σ i b <;> simp [u,v,q,h]
    have d : ¬(Same σ i a ∧ Same σ i b) :=
      fun h => v (connected.mpr ((connected.mp h.1).symm.trans (connected.mp h.2)))
    simp [u,v,d]
  simp [u]

theorem isolated_formula (σ : Equiv.Perm I) (i j a b : I) :
    ind (isolated σ i j a b) =
      ind (({i,j} : Finset I) ⊆ orbitIn univ σ i) -
      ind (({i,j,a} : Finset I) ⊆ orbitIn univ σ i) -
      ind (({i,j,b} : Finset I) ⊆ orbitIn univ σ i) +
      ind (({i,j,a,b} : Finset I) ⊆ orbitIn univ σ i) := by
  have r (x : I) : x ∈ orbitIn univ σ i ↔ Same σ i x :=
    mem_filter.trans (and_iff_right (mem_univ x))
  have t : Same σ i i := ⟨0,rfl⟩
  simp only [insert_subset_iff,singleton_subset_iff,r,t,true_and,isolated]
  by_cases g : Same σ i a <;> by_cases h : Same σ i b <;> simp [g,h]


def reciprocalCard (P : Finset I) := 1/(P.card:ℝ)

theorem product_mean (hi : i ∈ S) (hj : j ∈ S) (ha : a ∈ S) (hb : b ∈ S) :
    2 * (shuffle S).E (fun σ => kernel σ i j * kernel σ a b) =
      2 * reciprocalCard {i,j,a,b} + (1+ind (a=b)) *
      (reciprocalCard {i,j} - reciprocalCard {i,j,a} - reciprocalCard {i,j,b} + reciprocalCard {i,j,a,b}) := by
  have p : ({i,j,a,b} : Finset I) ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff,hi,hj,ha,hb,and_self]
  have v := isolated_mean ha hb i j
  simp only [kernel_piece,Law.add,mul_add (2:ℝ),v]
  simp only [isolated_formula,Law.add,Law.sub,reciprocalCard,
    joint_all (show i ∈ ({i,j,a,b} : Finset I) by simp) p,
    joint_all (show i ∈ ({i,j,a} : Finset I) by simp)
      (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr ha))),
    joint_all (show i ∈ ({i,j,b} : Finset I) by simp)
      (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hb))),
    joint_all (show i ∈ ({i,j} : Finset I) by simp)
      (insert_subset hi (singleton_subset_iff.mpr hj))]

end Marks

end PD3
