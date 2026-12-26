module

public import PD3.PermPieces

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Equiv Equiv.Perm Two
namespace Ewens

variable {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
  {f : J → I} {A B S : Finset I} {T U : Finset J} {x y : J} {π τ ρ : Perm J}

def pile (f : J → I) (S : Finset I) := univ.filter fun x => f x ∈ S

omit [DecidableEq J] in
@[simp] theorem pile_mem : x ∈ pile f S ↔ f x ∈ S := by simp [pile]

theorem pile_sdiff (f : J → I) (S A : Finset I) :
    pile f (S \ A) = pile f S \ pile f A := by ext; simp

theorem pile_disjoint (f : J → I) (S A : Finset I) :
    Disjoint (pile f A) (pile f (S \ A)) := by
  rw [pile_sdiff]
  exact disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u

omit [DecidableEq J] in
theorem pile_sub (f : J → I) (h : A ⊆ S) : pile f A ⊆ pile f S :=
  fun _ t => pile_mem.mpr (h (pile_mem.mp t))

def Fits (f : J → I) (S : Finset I) (π : Perm J) :=
  Inside π (pile f S) ∧ ∀ x ∈ pile f S, ∀ y, f x = f y → Same π x y

def choices (f : J → I) (S : Finset I) := univ.filter (Fits f S)

def full (A : Finset J) := univ.filter fun π => Inside π A ∧ One π A

def picks (f : J → I) (S A : Finset I) := (choices f S).filter fun π => One π (pile f A)

@[simp] theorem picks_mem : π ∈ picks f S A ↔ Fits f S π ∧ One π (pile f A) := by
  simp [picks,choices]

@[simp] theorem choices_mem : π ∈ choices f S ↔ Fits f S π := by simp [choices]

@[simp] theorem full_mem : π ∈ full T ↔ Inside π T ∧ One π T := by simp [full]

theorem merge (h : A ⊆ S) (a : π ∈ full (pile f A)) (b : τ ∈ choices f (S \ A)) :
    π*τ ∈ picks f S A := by
  obtain ⟨r,p⟩ := full_mem.mp a
  obtain ⟨q,t⟩ := choices_mem.mp b
  have d := pile_disjoint f S A
  have o : One (π*τ) (pile f A) := p.replace fun _ g => (product_left d q g).symm
  rw [picks_mem]
  refine ⟨⟨?_,?_⟩,o⟩
  · intro z e
    rw [Perm.mul_apply,q z (fun g => e (pile_sub f sdiff_subset g)),
      r z (fun g => e (pile_sub f h g))]
  intro x u y e
  by_cases l : x ∈ pile f A
  · exact o.2 _ l _ (pile_mem.mpr (by rw [←e]; exact pile_mem.mp l))
  have k : x ∈ pile f (S \ A) := by rw [pile_sdiff]; exact mem_sdiff.mpr ⟨u,l⟩
  exact (q.stable.agree (fun _ g => (product_right d r q g).symm) k).mp (t x k y e)

theorem split (w : ρ ∈ picks f S A) :
    ∃ π ∈ full (pile f A), ∃ τ ∈ choices f (S \ A), π*τ = ρ := by
  obtain ⟨⟨h,b⟩,e⟩ := picks_mem.mp w
  let π := clip ρ (pile f A) e.1
  have z : Stable ρ (pile f (S \ A)) := by
    intro x
    simp only [pile_sdiff,Finset.mem_sdiff,h.stable x,e.1 x]
  let τ := clip ρ (pile f (S \ A)) z
  have r : Inside π (pile f A) := clip_inside _
  have q : Inside τ (pile f (S \ A)) := clip_inside _
  have d := pile_disjoint f S A
  refine ⟨π,full_mem.mpr ⟨r,e.replace fun _ g => (clip_on _ g).symm⟩,τ,
    choices_mem.mpr ⟨q,?_⟩,?_⟩
  · intro x u y t
    exact (z.agree (τ := τ) (fun _ g => (clip_on _ g).symm) u).mp
      (b x (pile_sub f sdiff_subset u) y t)
  ext x
  by_cases u : x ∈ pile f A
  · rw [product_left d q u]; exact clip_on _ u
  by_cases v : x ∈ pile f (S \ A)
  · rw [product_right d r q v]; exact clip_on _ v
  rw [Perm.mul_apply,q x v,r x u,h _ (fun y => v (by rw [pile_sdiff]; exact mem_sdiff.mpr ⟨y,u⟩))]

theorem count_split (f : J → I) (h : A ⊆ S) :
    (picks f S A).card = (full (pile f A)).card * (choices f (S \ A)).card := by
  rw [← card_product]
  symm
  refine card_bij (fun z _ => z.1 * z.2) (fun z w =>
    merge h (mem_product.mp w).1 (mem_product.mp w).2) ?_ ?_
  · rintro ⟨π,τ⟩ w ⟨π',τ'⟩ w' e
    obtain ⟨u,v⟩ := mem_product.mp w
    obtain ⟨u',v'⟩ := mem_product.mp w'
    have p : Inside π (pile f A) := (full_mem.mp u).1
    have p' : Inside π' (pile f A) := (full_mem.mp u').1
    have d := pile_disjoint f S A
    have a : π = π' := by
      ext x
      by_cases g : x ∈ pile f A
      · exact (product_left d (choices_mem.mp v).1 g).symm.trans
          ((congrArg (fun t : Perm J => t x) e).trans (product_left d (choices_mem.mp v').1 g))
      rw [p _ g,p' _ g]
    change π*τ = π'*τ' at e
    subst π'
    exact Prod.ext rfl (mul_left_cancel e)
  intro σ g
  obtain ⟨π,a,τ,b,p⟩ := split g
  exact ⟨(π,τ),mem_product.mpr ⟨a,b⟩,p⟩

end Ewens

end PD3
