module

public import PD3.OrbitMix
public import PD3.PermMask

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Blocks
open Marks Equiv Equiv.Perm
variable {I : Type} [DecidableEq I] [Fintype I]
  {S B C : Finset I} {σ ρ : Perm I} {i j : I} {ε : ℝ}

abbrev ringAt (ρ : Perm I) (i : I) := orbitIn univ ρ i

def above (S : Finset I) (ρ : Perm I) (i : I) :=
  (S.image (ringAt ρ)).filter fun B => (ringAt ρ i).card < B.card

/-- Pool tied blocks under their first rank. The selected labels transform
equivariantly even for ties. For separated top ranks each is one orbit. -/
def groupAt (S : Finset I) (ρ : Perm I) (k : ℕ) :=
  S.filter fun i => (above S ρ i).card = k

theorem subset (S : Finset I) (ρ : Perm I) (k : ℕ) : groupAt S ρ k ⊆ S := filter_subset ..

theorem disjoint {k l : ℕ} (d : k ≠ l) (S : Finset I) (ρ : Perm I) :
    Disjoint (groupAt S ρ k) (groupAt S ρ l) :=
  Finset.disjoint_left.mpr fun _ a b => d ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

theorem ring_image (σ ρ : Perm I) (i : I) :
    ringAt (relabel σ ρ) (σ i) = (ringAt ρ i).image σ := by
  have t : Semiconj σ ρ (relabel σ ρ) := fun _ => (relabel_step ..).symm
  ext j
  simp only [ringAt,orbitIn,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,t.iterate_right k _⟩
  rintro ⟨x,⟨k,rfl⟩,rfl⟩
  exact ⟨k,(t.iterate_right k _).symm⟩

theorem above_image (h : σ.support ≤ S) (ρ : Perm I) (i : I) :
    above S (relabel σ ρ) (σ i) = (above S ρ i).image (image σ) := by
  ext B
  simp only [above,mem_filter,mem_image,ring_image σ,card_image_of_injective _ σ.injective]
  constructor
  · rintro ⟨⟨j,b,rfl⟩,u⟩
    obtain ⟨k,d,rfl⟩ := mem_image.mp (show j ∈ S.image σ by rwa [in_image h])
    rw [ring_image,card_image_of_injective _ σ.injective] at u
    exact ⟨_,⟨⟨k,d,rfl⟩,u⟩,(ring_image σ ρ k).symm⟩
  rintro ⟨_,⟨⟨k,d,rfl⟩,u⟩,rfl⟩
  exact ⟨⟨σ k,(in_set h k).mpr d,ring_image ..⟩,by rwa [card_image_of_injective _ σ.injective]⟩

theorem group_image (h : σ.support ≤ S) (ρ : Perm I) (k : ℕ) :
    groupAt S (relabel σ ρ) k = (groupAt S ρ k).image σ := by
  ext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  simp only [mem_image,σ.injective.eq_iff,exists_eq_right,groupAt,mem_filter,
    in_set h,above_image h,card_image_of_injective _ (image_injective σ.injective)]


open Stein
variable {k : ℕ}

def byRank (S : Finset I) (ρ : Perm I) (k : ℕ) : Fin k → Finset I :=
  fun i => groupAt S ρ i.val

def props (S : Finset I) (ρ : Perm I) (k : ℕ) :=
  fun i : Fin k => shareOf S (byRank S ρ k i)

def fractions (S : Finset I) (ρ : Perm I) (k : ℕ) :=
  fun i : Fin k => ((byRank S ρ k i).card : ℝ) / Fintype.card I

theorem props_image (h : σ.support ≤ S) (ρ : Perm I) (k : ℕ) :
    props S (relabel σ ρ) k = props S ρ k := by
  funext i
  rw [props,props,byRank,byRank,group_image h,shareOf,shareOf,card_image_of_injective _ σ.injective]

theorem fractions_image (h : σ.support ≤ S) (ρ : Perm I) (k : ℕ) :
    fractions S (relabel σ ρ) k = fractions S ρ k := by
  funext i
  rw [fractions,fractions,byRank,byRank,group_image h,card_image_of_injective _ σ.injective]

def bridgeQuad (p : Fin k → ℝ) (G : Fin k → Fin k → ℝ) :=
  ∑ i, ∑ j, ((if i = j then p i else 0) - p i * p j) * G i j

theorem rank_form (S : Finset I) (ρ : Perm I) (G : Fin k → Fin k → ℝ) :
    blockVar S (byRank S ρ k) G = bridgeQuad (props S ρ k) G := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst j
    rw [inter_self,ite_eq_left rfl]; rfl
  have v : Disjoint (byRank S ρ k i) (byRank S ρ k j) := disjoint (Fin.val_ne_of_ne e) _ _
  rw [ite_eq_right e,disjoint_iff_inter_eq_empty.mp v]
  simp [shareOf,props]


end Blocks

end PD3
