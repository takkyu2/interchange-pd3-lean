module

public import PD3.Splice

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Route Current
namespace Parts

variable {S : Type} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P : Finset S} {a b x y : S} {i j k r : ℕ}

def space (π : Equiv.Perm S) (P : Finset S) := (dead π P)ᶜ

theorem mem_space : x ∈ space π P ↔ Live π P x := by simp [space]

theorem travel (s : x ∈ space π P) (i : ℕ) : π^[i] x ∈ space π P := by
  induction i with
  | zero => assumption
  | succ i ih => rw [iterate_succ_apply',mem_space,live_iff]; exact mem_space.mp ih

theorem sub_space (h : a ∈ P) : inputs π P a ⊆ space π P := by
  intro z hz
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  exact travel (mem_space.mpr (pin_live _ h)) k

theorem to_next (h : x ∈ inputs π P a) (d : π x ∉ P) (u : a ∈ P) :
    π x ∈ inputs π P a := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  have y := mem_range.mp hk
  have b : k ≠ lag π P a := by
    intro e
    apply d
    rw [e,← iterate_succ_apply' π,iterate_succ_apply]
    exact (pin_live π u).mem
  exact mem_image.mpr ⟨k+1,mem_range.mpr (by omega),iterate_succ_apply' ..⟩

theorem cover (π : Equiv.Perm S) (P : Finset S) : P.biUnion (inputs π P) = space π P := by
  let U := P.biUnion (inputs π P)
  have m (x : S) (h : x ∈ P) : x ∈ U := mem_biUnion.mpr ⟨x,h,mem_inputs⟩
  have c : U.image π ⊆ U := by
    apply image_subset_iff.mpr
    intro x hx
    by_cases d : π x ∈ P
    · exact m _ d
    obtain ⟨a,h,k⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨a,h,to_next k d h⟩
  have y := eq_of_subset_of_card_le c (card_image_of_injective _ π.injective).ge
  have r : Closed π Uᶜ := by
    intro z
    rw [mem_compl,mem_compl,not_congr]
    constructor
    · intro h
      rw [← y] at h
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      exact π.injective e ▸ hx
    exact fun h => c (mem_image_of_mem _ h)
  apply Subset.antisymm
  · intro z hz
    obtain ⟨a,h,k⟩ := mem_biUnion.mp hz
    exact sub_space h k
  exact fun z hz => of_not_not fun n => mem_compl.mp hz (r.sub_dead
    (disjoint_left.mpr fun _ a b => mem_compl.mp b (m _ a)) (mem_compl.mpr n))

theorem owner (h : x ∈ space π P) : ∃ a ∈ P, x ∈ inputs π P a :=
  mem_biUnion.mp (by rwa [cover])

omit [Fintype S] in
theorem separated : Set.PairwiseDisjoint (↑P : Set S) (inputs π P) :=
  fun _ h _ g v => disjoint_left.mpr fun _ k l => v (input_unique h g k l)

theorem sum_parts {R : Type*} [AddCommMonoid R] (π : Equiv.Perm S) (P : Finset S)
    (f : S → R) : ∑ a ∈ P, ∑ x ∈ inputs π P a, f x = ∑ x ∈ space π P, f x := by
  rw [← sum_biUnion separated,cover]

omit [Fintype S] in
theorem injective (h : a ∈ P) :
    Set.InjOn (fun j => π^[j] a) (↑(range (lag π P a+1)) : Set ℕ) := by
  intro i hi j hj e
  have u := Nat.le_of_lt_succ (mem_range.mp hi)
  have v := Nat.le_of_lt_succ (mem_range.mp hj)
  exact le_antisymm (le_of_not_gt (fun d => Splice.before_ne h d u e.symm))
    (le_of_not_gt (fun d => Splice.before_ne h d v e))

omit [Fintype S] in
theorem card (π : Equiv.Perm S) (h : a ∈ P) :
    (inputs π P a).card = lag π P a+1 := by
  rw [inputs,card_image_of_injOn (injective h),card_range]

omit [Fintype S] in
theorem flow (π : Equiv.Perm S) (h : a ∈ P) (f : S → ℝ) :
    tailFlow π P f a = ∑ x ∈ inputs π P a, f x := by
  rw [inputs,sum_image (injective h)]
  rfl

theorem add_dead (h : x ∈ P) :
    lag π (P ∪ dead π P) x = lag π P x := by
  refine le_antisymm (lag_le (mem_union_left _ (pin_live π h).mem)) ?_
  have r := (pin_live π (mem_union_left (dead π P) h)).mem
  refine lag_le ((mem_union.mp r).resolve_right ?_)
  exact mem_compl.mp (travel (mem_space.mpr (pin_live π h)) (lag π (P ∪ dead π P) x+1))

end Parts

end PD3
