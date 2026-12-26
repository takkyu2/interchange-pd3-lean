module

public import PD3.Contact

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Current Parts
namespace Contact

variable {X : Type} [DecidableEq X] [Fintype X] {π τ : Equiv.Perm X}
  {P U V : Finset X} {x y a b : X} {W : X → X → ℝ}

def group (π : Equiv.Perm X) (P U : Finset X) := U.biUnion (inputs π P)

def different (π : Equiv.Perm X) (P : Finset X) (x y : X) :=
  ∃ a ∈ P, ∃ b ∈ P, x ∈ inputs π P a ∧ y ∈ inputs π P b ∧ a ≠ b

def cross (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) (x y : X) :=
  ind (different π P x y) * W x y

def size (π : Equiv.Perm X) (P U : Finset X) := ((group π P U).card : ℝ)

def rect (W : X → X → ℝ) (π : Equiv.Perm X) (P U V : Finset X) :=
  across (cross W π P) (group π P U) (group π P V)

omit [Fintype X] in
theorem different_flip (π : Equiv.Perm X) (P : Finset X) (x y : X) :
    different π P x y ↔ different π P y x := by
  constructor <;> rintro ⟨a,h,b,k,l,d,n⟩ <;> exact ⟨b,k,a,h,d,l,n.symm⟩

theorem Network.cuts (h : Network W) (π : Equiv.Perm X) (P : Finset X) :
    Network (cross W π P) := by
  refine ⟨fun _ _ => mul_nonneg (ind_mem _).1 (h.1 ..),?_,?_⟩
  · intro x y
    rw [cross,cross,different_flip,h.2.1 x y]
  intro x
  exact (sum_le_sum (s := univ) (fun _ _ =>
    mul_le_of_le_one_left (h.1 x _) (ind_mem _).2)).trans (h.2.2 x)

theorem diff_iff (ha : a ∈ P) (hx : x ∈ inputs π P a) :
    different π P x y ↔ y ∈ outside π P a := by
  constructor
  · rintro ⟨b,u,c,v,i,j,t⟩
    obtain rfl := input_unique ha u hx i
    exact mem_sdiff.mpr ⟨sub_space v j,fun l => t (input_unique ha v l j)⟩
  intro d
  obtain ⟨p,n⟩ := mem_sdiff.mp d
  obtain ⟨b,h,k⟩ := owner p
  exact ⟨a,ha,b,h,hx,k,by rintro rfl; exact n k⟩

theorem group_space (π : Equiv.Perm X) (h : U ⊆ P) : group π P U ⊆ space π P :=
  fun _ hz => by obtain ⟨a,m,t⟩ := mem_biUnion.mp hz; exact sub_space (h m) t

omit [Fintype X] in
theorem group_sum (π : Equiv.Perm X) (h : U ⊆ P) (f : X → ℝ) :
    ∑ x ∈ group π P U, f x = ∑ a ∈ U, ∑ x ∈ inputs π P a, f x :=
  sum_biUnion (fun _ g _ k => separated (h g) (h k))

omit [Fintype X] in
theorem size_sum (π : Equiv.Perm X) (h : U ⊆ P) :
    size π P U = ∑ a ∈ U, ((inputs π P a).card:ℝ) := by
  simpa [size] using group_sum π h (fun _ => (1:ℝ))

theorem group_all (π : Equiv.Perm X) (P : Finset X) : group π P P = space π P :=
  cover π P

theorem size_all (π : Equiv.Perm X) (P : Finset X) : size π P P = volume π P := by
  rw [size,group_all]; rfl

theorem size_le (π : Equiv.Perm X) (h : U ⊆ P) : size π P U ≤ volume π P :=
  Nat.cast_le.mpr (card_le_card (group_space π h))

theorem all_cross (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) :
    total W π P = across (cross W π P) univ univ := by
  unfold total across out
  rw [← sum_subset (f := fun x => ∑ y, cross W π P x y) (subset_univ (space π P)) (by
    intro x _ n
    apply sum_eq_zero
    intro y _
    have e : ¬ different π P x y := by
      rintro ⟨a,h,_,_,m,_⟩
      exact n (sub_space h m)
    rw [cross,ind_false e,zero_mul]),← sum_parts]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro x hx
  simp only [cross,diff_iff ha hx,ind,ite_mul,one_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter]

omit [Fintype X] in
theorem blocks (W : X → X → ℝ) (π : Equiv.Perm X) (u : U ⊆ P) (v : V ⊆ P) :
    rect W π P U V = ∑ a ∈ U, ∑ b ∈ V, block W π P a b := by
  unfold rect across
  rw [group_sum π u]
  apply sum_congr rfl
  intro a ha
  simp_rw [group_sum π v]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  have q (x y : X) (hx : x ∈ inputs π P a) (hy : y ∈ inputs π P b) :
      different π P x y ↔ a ≠ b := by
    constructor
    · rintro ⟨i,hi,j,hj,r,s,n⟩
      rwa [input_unique (u ha) hi hx r,input_unique (v hb) hj hy s]
    exact fun n => ⟨a,u ha,b,v hb,hx,hy,n⟩
  by_cases e : a = b
  · rw [block,ite_eq_left e]
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by
      rw [cross,q x y hx hy,ind_false (not_not.mpr e),zero_mul]
  rw [block,ite_eq_right e]
  exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
    rw [cross,q x y hx hy,ind_true e,one_mul]

theorem rect_total (W : X → X → ℝ) (π : Equiv.Perm X) (P : Finset X) :
    rect W π P P P = total W π P := by
  rw [rect,group_all]
  unfold across total out
  rw [← sum_parts]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro x hx
  simp only [cross,diff_iff ha hx,ind,ite_mul,one_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (show outside π P a ⊆ space π P from sdiff_subset)]

theorem Network.total_bound (h : Network W) (π : Equiv.Perm X) (P : Finset X) :
    0 ≤ total W π P ∧ total W π P ≤ 8*volume π P := by
  rw [← rect_total,rect,group_all]
  exact (h.cuts π P).bounds ..

end Contact

end PD3
