module

public import PD3.PathDistance

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks Marks Gap Gap.Wind VectorOrder
variable {s η K : ℝ} {n r k m j : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Equiv.Perm I} {S : Finset I}
  {a : Fin k → I} {y : I → Point 3 n}

open Equiv
variable {i : I} {u v : unitInterval} {b : I → R3}

/-- A whole orbit is required at each retained rank. For ties the test
may vanish, and no label ordering convention is needed on this event. -/
def launches (S : Finset I) (ρ : Perm I) (k : ℕ) :=
  (univ : Finset (Fin k → I)).filter fun a => ∀ j, ringAt ρ (a j) = byRank S ρ k j

theorem launch_iff : a ∈ launches S ρ k ↔ ∀ j, ringAt ρ (a j) = byRank S ρ k j := by
  rw [launches,mem_filter,and_iff_right (mem_univ _)]

theorem launch_mem (h : a ∈ launches S ρ k) (j : Fin k) : a j ∈ byRank S ρ k j :=
  (launch_iff.mp h j) ▸ (show a j ∈ ringAt ρ (a j) from self_mem ρ (mem_univ _))

theorem launches_eq (h : resolved s n r k η ω y) :
    launches (liveSet s n ω r y) (Marks.order (physical s n ω) y) k = starts s n k ω y := by
  ext a
  rw [launch_iff,starts,in_choices]
  simp only [byRank,h.group_eq (j := _) (Fin.isLt _)]
  refine ⟨fun t i => ?_,fun e i => h.ring (e i)⟩
  rw [← t i]
  exact self_mem _ (mem_univ _)

theorem launches_shift (h : σ.support ≤ S) (ρ : Perm I) (k : ℕ) :
    launches S (relabel σ ρ) k = (launches S ρ k).image (fun a => σ ∘ a) := by
  ext a
  rw [mem_image,launch_iff]
  constructor
  · intro x
    refine ⟨σ.symm ∘ a,launch_iff.mpr fun j => ?_,funext fun _ => σ.apply_symm_apply _⟩
    apply image_injective σ.injective
    rw [← ring_image,comp_apply,Equiv.apply_symm_apply,x j,byRank,group_image h]; rfl
  rintro ⟨f,e,rfl⟩ j
  rw [comp_apply,ring_image,launch_iff.mp e j,byRank,byRank,group_image h]

def prefixSet (ρ : Perm I) (i : I) (u : unitInterval) :=
  strip ρ (ρ i) (tick u (ringAt ρ i).card)

omit [DecidableEq I] in
theorem ring_forward (ρ : Perm I) (i : I) : ringAt ρ (ρ i) = ringAt ρ i :=
  orbit_step ρ.injective (fun _ _ => mem_univ _) i

omit [DecidableEq I] in
theorem fits (ρ : Perm I) (i : I) (u : unitInterval) :
    tick u (ringAt ρ i).card ≤ (ringAt ρ (ρ i)).card := by
  rw [ring_forward]; exact tick_le ..

theorem prefix_card (ρ : Perm I) (i : I) (u : unitInterval) :
    (prefixSet ρ i u).card = tick u (ringAt ρ i).card := strip_card (fits ρ i u)

theorem prefix_in (ρ : Perm I) (i : I) (u : unitInterval) :
    prefixSet ρ i u ⊆ ringAt ρ i := by
  intro j a
  obtain ⟨t,_,rfl⟩ := mem_image.mp a
  exact mem_filter.mpr ⟨mem_univ _,t+1,rfl⟩

theorem prefix_mono (ρ : Perm I) (i : I) : Monotone (prefixSet ρ i) :=
  fun _ _ h => image_mono (fun j => ρ^[j] (ρ i)) (range_mono (tick_mono h _))

theorem prefix_image (σ ρ : Perm I) (i : I) (u : unitInterval) :
    prefixSet (relabel σ ρ) (σ i) u = (prefixSet ρ i u).image σ := by
  have t : Semiconj σ ρ (relabel σ ρ) := fun _ => (relabel_step ..).symm
  rw [prefixSet,prefixSet,ring_image,card_image_of_injective _ σ.injective,relabel_step]
  unfold strip
  rw [image_image]
  exact image_congr fun j _ => (t.iterate_right j (ρ i)).symm

theorem prefix_inter (ρ : Perm I) (i : I) (u v : unitInterval) :
    prefixSet ρ i u ∩ prefixSet ρ i v = prefixSet ρ i (min u v) := by
  rcases le_total u v with h|h
  · rw [min_eq_left h,inter_eq_left.mpr (prefix_mono ρ i h)]
  rw [min_eq_right h,inter_eq_right.mpr (prefix_mono ρ i h)]


theorem over_shift (h : σ.support ≤ S) (ρ : Perm I) (F : (Fin k → I) → ℝ) :
    over (launches S (relabel σ ρ) k) F =
      over (launches S ρ k) (fun a => F (σ ∘ a)) := by
  rw [launches_shift h]
  exact over_image (fun _ _ e => funext fun i => σ.injective (congrFun e i)) _ _

theorem prefix_sub (h : a ∈ launches S ρ k) (j : Fin k) (u : unitInterval) :
    prefixSet ρ (a j) u ⊆ byRank S ρ k j :=
  (prefix_in ρ (a j) u).trans (launch_iff.mp h j).subset

theorem prefix_live (h : a ∈ launches S ρ k) (j : Fin k) (u : unitInterval) :
    prefixSet ρ (a j) u ⊆ S := (prefix_sub h j u).trans (Blocks.subset ..)

theorem prefix_split (h : a ∈ launches S ρ k) {j l : Fin k} (e : j ≠ l)
    (u v : unitInterval) : Disjoint (prefixSet ρ (a j) u) (prefixSet ρ (a l) v) :=
  (Blocks.disjoint (Fin.val_ne_of_ne e) S ρ).mono (prefix_sub h j u) (prefix_sub h l v)


end ArcRoot

end PD3
