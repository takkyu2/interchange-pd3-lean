module

public import PD3.TwoStarts
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Equiv Equiv.Perm Two
namespace Ewens

variable {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
  {f : J → I} {A B S : Finset I} {T U : Finset J} {x y : J} {π τ ρ : Perm J}

omit [DecidableEq J] in
theorem connected : Same π x y ↔ SameCycle π x y := by
  constructor
  · rintro ⟨k,rfl⟩
    exact (sameCycle_pow_right (f := π) (n := k)).mpr SameCycle.rfl
  exact fun h => h.exists_nat_pow_eq

def Stable (π : Perm J) (T : Finset J) := ∀ x, π x ∈ T ↔ x ∈ T

def Inside (π : Perm J) (T : Finset J) := ∀ x, x ∉ T → π x = x

def One (π : Perm J) (T : Finset J) :=
  Stable π T ∧ ∀ x ∈ T, ∀ y ∈ T, Same π x y

omit [DecidableEq J] [Fintype J] in
theorem Inside.stable (h : Inside π T) : Stable π T := by
  intro x
  by_cases a : x ∈ T
  · rw [iff_true_intro a,iff_true]
    by_contra u
    exact u (by rw [π.injective (h _ u)]; exact a)
  rw [h x a]

theorem Stable.compl (h : Stable π T) : Stable π (univ \ T) := by
  intro x
  simp [h x]

omit [DecidableEq J] [Fintype J] in
theorem Stable.orbit (h : Stable π T) (a : x ∈ T) (e : Same π x y) : y ∈ T := by
  obtain ⟨k,rfl⟩ := e
  induction k with
  | zero => exact a
  | succ k ih => rw [iterate_succ_apply',h]; exact ih

omit [DecidableEq J] [Fintype J] in
theorem Stable.agree (h : Stable π T) (g : ∀ z ∈ T, π z = τ z) (a : x ∈ T) :
    Same π x y ↔ Same τ x y := by
  have b (k : ℕ) : π^[k] x = τ^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply' τ,g _ (h.orbit a ⟨k,rfl⟩),ih]
  simp only [Same,b]

omit [Fintype J] in
theorem Stable.replace (h : Stable π T) (g : ∀ z ∈ T, π z = τ z)
    : Stable τ T := by
  have a : T.image π = T := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun z u => (h z).mpr u) (card_image_of_injective T π.injective).ge
  intro x
  constructor
  · intro u
    obtain ⟨y,v,w⟩ := mem_image.mp (a.symm ▸ u : τ x ∈ T.image π)
    exact τ.injective ((g y v).symm.trans w) ▸ v
  intro u
  rw [← g x u]
  exact (h x).mpr u

omit [Fintype J] in
theorem One.replace (h : One π T) (g : ∀ z ∈ T, π z = τ z) : One τ T :=
  ⟨h.1.replace g,fun _ a _ b => (h.1.agree g a).mp (h.2 _ a _ b)⟩

def clip (π : Perm J) (T : Finset J) (h : Stable π T) : Perm J where
  toFun x := if x ∈ T then π x else x
  invFun x := if x ∈ T then π.symm x else x
  left_inv x := by by_cases u : x ∈ T <;> simp [u,h x]
  right_inv x := by
    have e : π.symm x ∈ T ↔ x ∈ T := by rw [← h (π.symm x),π.apply_symm_apply]
    by_cases u : x ∈ T <;> simp [u,e]

omit [Fintype J] in
theorem clip_on (h : Stable π T) (a : x ∈ T) : clip π T h x = π x := ite_eq_left a

omit [Fintype J] in
theorem clip_inside (h : Stable π T) : Inside (clip π T h) T := fun _ e => ite_eq_right e

omit [Fintype J] [DecidableEq J] in
theorem product_left (u : Disjoint T U) (g : Inside τ U) (a : x ∈ T) :
    (π*τ) x = π x := by rw [mul_apply,g x (disjoint_left.mp u a)]

omit [Fintype J] [DecidableEq J] in
theorem product_right (u : Disjoint T U) (h : Inside π T) (g : Inside τ U) (b : x ∈ U) :
    (π*τ) x = τ x := by
  rw [mul_apply,h _ (disjoint_left.mp u.symm ((g.stable x).mpr b))]

end Ewens

end PD3
