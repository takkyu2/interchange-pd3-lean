module

public import PD3.Orbits
public import Toth34.Marks

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
variable {X : Type} [DecidableEq X] {A : Finset X} {π : X → X} {x : X}
  {p : ℝ}

def random (A : Finset X) (p : ℝ) (f : Finset X → ℝ) :=
  (chooseSet (↥A) p).E fun B => f (B.image Subtype.val)

theorem random_const (A : Finset X) (p c : ℝ) :
    random A p (fun _ => c) = c := Law.const ..

theorem random_sum {I : Type*} (A : Finset X) (p : ℝ) (I' : Finset I) (f : I → Finset X → ℝ) :
    random A p (fun B => ∑ i ∈ I', f i B) = ∑ i ∈ I', random A p (f i) :=
  Law.sum (chooseSet (↥A) p) I' (fun i B => f i (B.image Subtype.val))

theorem force (hp : p ∈ Set.Icc 0 1) (hx : x ∈ A) (f : Finset X → ℝ) :
    random A p (fun B => ind (x ∈ B) * f B) = p * random A p (fun B => f (insert x B)) := by
  have e (B : Finset (↥A)) : x ∈ B.image Subtype.val ↔ (⟨x,hx⟩ : ↥A) ∈ B := by
    rw [mem_image]
    exact ⟨fun ⟨y,h,e⟩ => (show y = ⟨x,hx⟩ from Subtype.ext e) ▸ h,
      fun h => ⟨_,h,rfl⟩⟩
  simp only [random,e]
  rw [choose_force hp.1 hp.2]
  simp only [image_insert]

theorem void_prob (hp : p ∈ Set.Icc 0 1) {U : Finset X} (hu : U ⊆ A) :
    random A p (fun B => ind (Disjoint U B)) = (1-p)^U.card := by
  let W := U.preimage (Subtype.val : ↥A → X) Subtype.val_injective.injOn
  have a (B : Finset (↥A)) : Disjoint U (B.image Subtype.val) ↔ Disjoint W B := by
    simp [W,disjoint_right]
  have b : W.image Subtype.val = U := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mem_preimage.mp hz
    intro hy
    exact mem_image.mpr ⟨⟨y,hu hy⟩,mem_preimage.mpr hy,rfl⟩
  have c : W.card = U.card := by
    rw [← b,card_image_of_injective _ Subtype.val_injective]
  simp only [random,a]
  exact (choose_void hp.1 hp.2 W).trans (by rw [c])

def interiorSites (π : X → X) (x : X) (j : ℕ) : Finset X :=
  (range j).image (fun k => π^[k+1] x)

/-- The two endpoints are pinned and none of the j interior points is pinned.
The right endpoint may equal the left one. -/
def arc (π : X → X) (x : X) (j : ℕ) (B : Finset X) : Prop :=
  x ∈ B ∧ π^[j+1] x ∈ B ∧ Disjoint (interiorSites π x j) B

theorem interior_mem {j : ℕ} {B : Finset X} :
    Disjoint (interiorSites π x j) B ↔ ∀ k < j, π^[k+1] x ∉ B := by
  simp [interiorSites,disjoint_left]

theorem arc_long {j : ℕ} {B : Finset X} (h : arc π x j B) : Long π x j :=
  fun k hk e => (interior_mem.mp h.2.2 k hk) (e.symm ▸ h.1)

theorem arc_iff {j : ℕ} {B : Finset X} :
    arc π x j B ↔ x ∈ B ∧ π^[j+1] x ∈ B ∧ ∀ k < j, π^[k+1] x ∉ B := by
  rw [arc,interior_mem]

theorem unique_arc (hi : Injective π) (hm : ∀ z ∈ A, π z ∈ A)
    (hx : x ∈ A) {B : Finset X} (hb : x ∈ B) :
    ∃! j : ℕ, j < A.card ∧ arc π x j B := by
  let r := (orbitIn A π x).card
  have rpos : 0 < r := card_pos.mpr ⟨_,self_mem _ hx⟩
  have rle : r ≤ A.card := card_le_card (filter_subset ..)
  have q : ∃ j : ℕ, π^[j+1] x ∈ B := by
    refine ⟨r-1,?_⟩
    rw [Nat.sub_add_cancel rpos,show π^[r] x = _ from first_lap hi hm hx]
    exact hb
  let j := Nat.find q
  have a : arc π x j B := arc_iff.mpr ⟨hb,Nat.find_spec q,fun _ h => Nat.find_min q h⟩
  have b := (long_iff hi hm hx j).mp (arc_long a)
  refine ⟨j,⟨b.trans_le rle,a⟩,?_⟩
  intro k hk
  exact le_antisymm (le_of_not_gt fun h => interior_mem.mp hk.2.2.2 j h a.2.1)
    (Nat.find_min' q hk.2.2.1)

end Pin

end PD3
