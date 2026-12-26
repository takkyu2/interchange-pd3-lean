module

public import PD3.SurveyUniform

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  {G : Ground X} {N r d b : ℕ} (C : Chart 3 N G)

def lengthNeeded (b d : ℕ) := (b+1)*(2*d+1)

def spanBlock (d i : ℕ) :=
  (range (2*d+1)).image fun k => C.proj (axis (i*(2*d+1)+k))

theorem block_in {i : ℕ} (a : i ≤ b) : spanBlock C d i ⊆ diagonal C (lengthNeeded b d) := by
  intro z hz
  obtain ⟨k,p,rfl⟩ := mem_image.mp hz
  have h := mem_range.mp p
  have e := Nat.mul_le_mul_right (2*d+1) a
  exact mem_image.mpr ⟨_,mem_range.mpr (by unfold lengthNeeded; rw [Nat.add_mul,one_mul]; omega),rfl⟩

theorem block_ne (i d : ℕ) : (spanBlock C d i).Nonempty :=
  ⟨_,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩

theorem block_spans (h : 4 * lengthNeeded b d < N) {i : ℕ} (a : i ≤ b) :
    Spans G d (spanBlock C d i) := by
  have e := Nat.mul_le_mul_right (2*d+1) a
  unfold lengthNeeded at h
  rw [Nat.add_mul,one_mul] at h
  intro x hx k hk
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  have y := mem_range.mp hn
  by_cases u : n ≤ d
  · refine ⟨_,mem_image.mpr ⟨n+k,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [along C (by omega) (by omega)]
    omega
  refine ⟨_,mem_image.mpr ⟨n-k,mem_range.mpr (by omega),rfl⟩,?_⟩
  rw [C.symm,along C (by omega) (by omega)]
  omega

theorem blocks_order (h : 4 * lengthNeeded b d < N) {i j : ℕ} (a : j ≤ b) (c : i < j) :
    Disjoint (spanBlock C d i) (spanBlock C d j) := by
  refine disjoint_left.mpr fun z g t => ?_
  obtain ⟨k,hk,rfl⟩ := mem_image.mp g
  obtain ⟨m,hm,y⟩ := mem_image.mp t
  have u := mem_range.mp hk
  have v := mem_range.mp hm
  have s := Nat.mul_le_mul_right (2*d+1) a
  have o := Nat.mul_le_mul_right (2*d+1) (Nat.succ_le_of_lt c)
  rw [Nat.succ_mul] at o
  unfold lengthNeeded at h
  rw [Nat.add_mul,one_mul] at h
  have e := along C (x := i*(2*d+1)+k) (y := j*(2*d+1)+m) (by omega) (by omega)
  rw [y,G.self] at e
  omega

theorem block_free (h : 4 * lengthNeeded b d < N) {U : Finset X} (m : U.card ≤ b) :
    ∃ i ≤ b, Disjoint U (spanBlock C d i) := by
  by_contra! y
  have w (i : Fin (b+1)) : ∃ z ∈ U, z ∈ spanBlock C d i :=
    not_disjoint_iff.mp (y i (Nat.le_of_lt_succ i.isLt))
  choose z u p using w
  have k : Injective z := by
    intro i j e
    rcases lt_trichotomy i j with c|c|c
    · exact (disjoint_left.mp (blocks_order C h (Nat.le_of_lt_succ j.isLt) c)
        (p i) (e.symm ▸ p j)).elim
    · exact c
    exact (disjoint_left.mp (blocks_order C h (Nat.le_of_lt_succ i.isLt) c)
      (p j) (e ▸ p i)).elim
  have v := card_le_card (show univ.image z ⊆ U from image_subset_iff.mpr fun _ _ => u _)
  rw [card_image_of_injective _ k,card_univ,Fintype.card_fin] at v
  omega

theorem Survey.usable_of_line (D : Survey I X) (h : 4 * lengthNeeded b d < N)
    (a : r ≤ d) (w : D.chosen.card ≤ b)
    (m : diagonal C (lengthNeeded b d) ⊆ insert D.x D.A) : D.Usable G N r d := by
  obtain ⟨i,k,e⟩ := block_free C h ((card_image_le (f := Prod.snd)).trans w)
  have t : 2*d+1 ≤ (b+1)*(2*d+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
  unfold lengthNeeded at h
  refine ⟨a,by omega,spanBlock C d i,block_spans C h k,block_ne C i d,(block_in C k).trans m,?_⟩
  intro x hx g
  exact disjoint_left.mp e (mem_image.mpr ⟨_,g,rfl⟩) hx

end Gap

end PD3
