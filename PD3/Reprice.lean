module

public import PD3.PathContact

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Current Parts
namespace Contact

variable {X : Type} [DecidableEq X] [Fintype X] {π τ : Equiv.Perm X}
  {P U V : Finset X} {x y a b : X} {W : X → X → ℝ}

open Splice
variable {i j g : ℕ} {Y : X → X → ℝ}

def allowed (π : Equiv.Perm X) (P : Finset X) (u v : X) :=
  u ∉ P ∧ v ∉ P ∧ different π P u v

def localChange (W Y : X → X → ℝ) (u v : X) :=
  ∀ z t, z ≠ u → z ≠ v → t ≠ u → t ≠ v → W z t = Y z t

omit [Fintype X] in
theorem previous (h : a ∈ P) (z : π x ∉ P) (d : π x ∈ inputs π P a) : x ∈ inputs π P a := by
  obtain ⟨k,hk,e⟩ := mem_image.mp d
  have t := mem_range.mp hk
  cases k with
  | zero =>
    change a = π x at e
    exact (z (e ▸ h)).elim
  | succ k =>
    rw [iterate_succ_apply'] at e
    exact mem_image.mpr ⟨k,mem_range.mpr (by omega),π.injective e⟩

omit [Fintype X] in
theorem witnesses (d : allowed π P (π x) (π y)) (f : Flip π τ x y) :
    ∃ a b i j, Cut π τ P a b i j ∧ π^[i] a = x ∧ π^[j] b = y := by
  obtain ⟨n,m,a,h,b,k,u,v,e⟩ := d
  obtain ⟨i,hi,r⟩ := mem_image.mp (previous h n u)
  obtain ⟨j,hj,s⟩ := mem_image.mp (previous k m v)
  exact ⟨a,b,i,j,⟨h,k,e,Nat.le_of_lt_succ (mem_range.mp hi),
    Nat.le_of_lt_succ (mem_range.mp hj),by rwa [r,s]⟩,r,s⟩

theorem reversible (d : allowed π P (π x) (π y)) (f : Flip π τ x y) :
    allowed τ P (τ x) (τ y) ∧ volume τ P = volume π P := by
  obtain ⟨a,b,i,j,c,r,s⟩ := witnesses d f
  have u : τ x ∉ P := by rw [f.left]; exact d.2.1
  have v : τ y ∉ P := by rw [f.right]; exact d.1
  have k : x ∈ inputs τ P a := by rw [← r,← c.front le_rfl]; exact before_end c.reverse.ia
  have l : y ∈ inputs τ P b := by rw [← s,← c.comm.front le_rfl]; exact before_end c.reverse.jb
  refine ⟨⟨u,v,a,c.ha,b,c.hb,to_next k u c.ha,to_next l v c.hb,c.ne⟩,?_⟩
  simp only [volume,space,c.preserves]

theorem far_agree (c : Cut π τ P a b i j)
    (n : x ∉ inputs π P a ∪ inputs π P b) :
    different π P x y ↔ different τ P x y := by
  have e : space π P = space τ P := by rw [space,space,c.preserves]
  by_cases l : x ∈ space π P
  · obtain ⟨d,h,k⟩ := owner l
    have u : d ≠ a := fun v => n (mem_union_left _ (v ▸ k))
    have v : d ≠ b := fun v => n (mem_union_right _ (v ▸ k))
    have t := (c.unchanged h u v).2.2
    rw [diff_iff h k,diff_iff h (show x ∈ inputs τ P d by rwa [t]),outside,outside,t,e]
  have z : x ∉ space τ P := by rwa [← e]
  constructor
  · rintro ⟨_,h,_,_,k,_⟩
    exact (l (sub_space h k)).elim
  rintro ⟨_,h,_,_,k,_⟩
  exact (z (sub_space h k)).elim

theorem local_total (n : Network W) (m : Network Y) (U : Finset X)
    (e : ∀ x ∉ U, ∀ y ∉ U, cross W π P x y = cross Y τ P x y) :
    total Y τ P ≤ total W π P + 16*U.card := by
  rw [all_cross,all_cross]
  have z : across (cross Y τ P) (univ \ U) (univ \ U) =
      across (cross W π P) (univ \ U) (univ \ U) :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
      (e x (mem_sdiff.mp hx).2 y (mem_sdiff.mp hy).2).symm
  refine ((m.cuts τ P).skip univ univ U).trans ?_
  rw [z]
  exact add_le_add ((n.cuts π P).mono sdiff_subset sdiff_subset) le_rfl

theorem switch_price (n : Network W) (m : Network Y) (u : localChange W Y (π x) (π y))
    (d : allowed π P (π x) (π y)) (f : Flip π τ x y) (t : small π P g) :
    total Y τ P ≤ total W π P + 32*g := by
  obtain ⟨a,b,i,j,c,r,s⟩ := witnesses d f
  let U := inputs π P a ∪ inputs π P b
  have z : U.card ≤ 2*g := (card_union_le ..).trans
    ((Nat.add_le_add (t _ c.ha) (t _ c.hb)).trans_eq (two_mul _).symm)
  have h : π x ∈ U :=
    mem_union_left _ (to_next (r ▸ before_end c.ia) d.1 c.ha)
  have k : π y ∈ U :=
    mem_union_right _ (to_next (s ▸ before_end c.jb) d.2.1 c.hb)
  refine le_trans (local_total (π := π) n m U ?_) ?_
  · intro z hz w hw
    rw [cross,cross,far_agree c hz,u z w (by rintro rfl; exact hz h)
      (by rintro rfl; exact hz k) (by rintro rfl; exact hw h) (by rintro rfl; exact hw k)]
  have q : (U.card:ℝ) ≤ 2*g := by exact_mod_cast z
  linarith


end Contact

end PD3
