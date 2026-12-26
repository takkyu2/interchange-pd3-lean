module

public import PD3.Rectangle
public import PD3.Toggle

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Current Parts
namespace Contact

variable {X : Type} [DecidableEq X] [Fintype X] {π τ : Equiv.Perm X}
  {P U V : Finset X} {x y a b : X} {W : X → X → ℝ}

variable {r g : ℕ}

def path (π : Equiv.Perm X) (x : X) (r : ℕ) := (range r).image (fun i => π^[i+1] x)
def interior (π : Equiv.Perm X) (P : Finset X) (x : X) (r : ℕ) :=
  P.filter fun a => inputs π P a ⊆ path π x r

omit [Fintype X] in
theorem inner_sub (π : Equiv.Perm X) (P : Finset X) (x : X) (r : ℕ) :
    interior π P x r ⊆ P := filter_subset ..

omit [Fintype X] in
theorem inner_path (π : Equiv.Perm X) (P : Finset X) (x : X) (r : ℕ) :
    group π P (interior π P x r) ⊆ path π x r := by
  intro y hy
  obtain ⟨a,h,d⟩ := mem_biUnion.mp hy
  exact (mem_filter.mp h).2 d

omit [Fintype X] [DecidableEq X] in
theorem forward_inj (h : Long π x r) :
    Set.InjOn (fun i => π^[i+1] x) (↑(range r) : Set ℕ) := by
  have a {i j : ℕ} (d : i < j) (g : j < r) (e : π^[i+1] x = π^[j+1] x) : False :=
    h (j-i-1) (by omega) (π.injective.iterate (i+1)
      (by rw [← iterate_add_apply,show i+1+(j-i-1+1) = j+1 by omega,e]))
  intro i hi j hj e
  exact le_antisymm (le_of_not_gt fun d => a d (mem_range.mp hi) e.symm)
    (le_of_not_gt fun d => a d (mem_range.mp hj) e)

omit [Fintype X] in
theorem path_card (h : Long π x r) : (path π x r).card = r :=
  (card_image_of_injOn (forward_inj h)).trans (card_range _)

theorem middle (s : small π P g) (v : x ∈ space π P) {i : ℕ} (l : g ≤ i) (u : i+g < r) :
    π^[i+1] x ∈ group π P (interior π P x r) := by
  obtain ⟨a,h,k⟩ := owner (travel v (i+1))
  refine mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨h,?_⟩,k⟩
  obtain ⟨j,hj,e⟩ := mem_image.mp k
  have z := s a h
  rw [Parts.card _ h] at z
  have d := mem_range.mp hj
  have b : a = π^[i+1-j] x := π.injective.iterate j (by
    rw [← iterate_add_apply,Nat.add_sub_of_le (by omega : j ≤ i+1),e])
  intro y hy
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  have := mem_range.mp ht
  rw [b,← iterate_add_apply]
  exact mem_image.mpr ⟨t+i-j,mem_range.mpr (by omega),
    by rw [show t+i-j+1=t+(i+1-j) by omega]⟩

theorem inner_card (s : small π P g) (v : x ∈ space π P) (h : Long π x r) :
    r ≤ (group π P (interior π P x r)).card + 2*g := by
  let A := Ico g (r-g)
  have k : A ⊆ range r := fun i hi =>
    mem_range.mpr ((mem_Ico.mp hi).2.trans_le (Nat.sub_le ..))
  have d : A.image (fun i => π^[i+1] x) ⊆ group π P (interior π P x r) :=
    image_subset_iff.mpr fun i hi => middle s v (mem_Ico.mp hi).1
      (by have := (mem_Ico.mp hi).2; omega)
  have t := card_le_card d
  rw [card_image_of_injOn ((forward_inj h).mono (coe_subset.mpr k)),Nat.card_Ico] at t
  omega

omit [DecidableEq X] in
theorem Network.mono (h : Network W) {U' V' : Finset X} (u : U ⊆ U') (v : V ⊆ V') :
    across W U V ≤ across W U' V' := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => (h.paid ..).1))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => h.1 ..)

theorem Network.more_left (h : Network W) {U' : Finset X} (u : U ⊆ U') (V : Finset X) :
    across W U' V ≤ across W U V + 8*((U'.card:ℝ) - U.card) := by
  have c := (h.bounds (U' \ U) V).2
  rw [card_sdiff_of_subset u,Nat.cast_sub (card_le_card u)] at c
  rw [add_comm]
  exact (sum_sdiff u (f := fun x => ∑ y ∈ V, W x y)).ge.trans (add_le_add c le_rfl)

theorem Network.more (h : Network W) {U' V' : Finset X} (u : U ⊆ U') (v : V ⊆ V') :
    across W U' V' ≤ across W U V + 8*((U'.card:ℝ) - U.card + (V'.card - (V.card:ℝ))) := by
  have d := h.more_left v U
  rw [h.symm V' U,h.symm V U] at d
  linarith only [h.more_left u V',d]

theorem Network.skip (h : Network W) (U V P : Finset X) :
    across W U V ≤ across W (U \ P) (V \ P) + 16*P.card := by
  have a (T : Finset X) : (T.card:ℝ) ≤ (T \ P).card + (P.card:ℝ) := by
    exact_mod_cast (card_le_card (show T ⊆ T \ P ∪ P by
      intro x hx
      by_cases d : x ∈ P
      · exact mem_union_right _ d
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,d⟩))).trans (card_union_le ..)
  linarith only [a U,a V,h.more (sdiff_subset : U \ P ⊆ U) (sdiff_subset : V \ P ⊆ V)]

end Contact

end PD3
