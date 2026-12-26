module

public import PD3.Transfer

/-! The cycle partition for the actual first-return map. -/

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

section Finite
variable {X : Type} [DecidableEq X] {A : Finset X} {π : X → X} {x : X}

def cycles (A : Finset X) (π : X → X) := A.image (orbitIn A π)

omit [DecidableEq X] in
theorem iterate_mem (hm : ∀ z ∈ A, π z ∈ A) (hx : x ∈ A) (n : ℕ) : π^[n] x ∈ A := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact hm _ ih

omit [DecidableEq X] in
theorem early_ne (hi : Injective π) {t : ℕ} (h : Long π x t)
    {i j : ℕ} (lt : i < j) (le : j ≤ t) : π^[i] x ≠ π^[j] x := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt lt
  have e : j = i + (k+1) := by omega
  rw [e,iterate_add_apply]
  exact fun eq => h k (by omega) ((hi.iterate i) eq.symm)

omit [DecidableEq X] in
theorem initial_inj (hi : Injective π) {t : ℕ} (h : Long π x t) :
    Set.InjOn (fun i => π^[i] x) ↑(range (t+1)) := by
  intro i hi' j hj' e
  have a := mem_range.mp hi'
  have b := mem_range.mp hj'
  rcases lt_trichotomy i j with l|rfl|l
  · exact (early_ne hi h l (by omega) e).elim
  · rfl
  exact (early_ne hi h l (by omega) e.symm).elim

theorem long_iff (hi : Injective π) (hm : ∀ z ∈ A, π z ∈ A) (hx : x ∈ A) (t : ℕ) :
    Long π x t ↔ t < (orbitIn A π x).card := by
  constructor
  · intro h
    have sub : (range (t+1)).image (fun i => π^[i] x) ⊆ orbitIn A π x := by
      intro y hy
      obtain ⟨n,_,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨iterate_mem hm hx n,n,rfl⟩
    have c := card_le_card sub
    rw [card_image_of_injOn (initial_inj hi h),card_range] at c
    exact c
  exact fun e => of_not_not (fun h => (not_le_of_gt e) (short_card A π x t h))

omit [DecidableEq X] in
theorem self_mem (π : X → X) (hx : x ∈ A) : x ∈ orbitIn A π x :=
  mem_filter.mpr ⟨hx,0,rfl⟩

theorem cycle_nonempty {C : Finset X} (h : C ∈ cycles A π) : C.Nonempty := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact ⟨_,self_mem _ hy⟩

theorem first_lap (hi : Injective π) (hm : ∀ z ∈ A, π z ∈ A) (hx : x ∈ A) :
    π^[(orbitIn A π x).card] x = x := by
  let j := (orbitIn A π x).card
  have hj : ¬ Long π x j := fun h => (lt_irrefl j) ((long_iff hi hm hx _).mp h)
  unfold Long at hj
  push Not at hj
  obtain ⟨k,hk,he⟩ := hj
  have hjk : j ≤ k+1 := short_card _ _ _ _ (fun b => b k (by omega) he)
  change π^[j] x = x
  rw [show j = k+1 by omega,he]

theorem lap_sum {M : Type*} [AddCommMonoid M] (hi : Injective π)
    (hm : ∀ z ∈ A, π z ∈ A) (hx : x ∈ A) (f : X → M) :
    ∑ i ∈ range (orbitIn A π x).card, f (π^[i] x) =
      ∑ y ∈ orbitIn A π x, f y := by
  let j := (orbitIn A π x).card
  have hj : 0 < j := card_pos.mpr ⟨_,self_mem _ hx⟩
  have hi' : Set.InjOn (fun i => π^[i] x) ↑(range j) := by
    have a := initial_inj hi ((long_iff hi hm hx (j-1)).mpr (show j-1 < j by omega))
    rwa [Nat.sub_add_cancel hj] at a
  have eq : (range j).image (fun i => π^[i] x) = orbitIn A π x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨n,_,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨iterate_mem hm hx n,n,rfl⟩
    rw [card_image_of_injOn hi',card_range]
  exact (sum_image (f := f) hi').symm.trans (congrArg (fun C => ∑ y ∈ C, f y) eq)

theorem regroup {M : Type*} [AddCommMonoid M] (hi : Injective π)
    (hm : ∀ z ∈ A, π z ∈ A) (f : X → M) :
    ∑ C ∈ cycles A π, ∑ x ∈ C, f x = ∑ x ∈ A, f x := by
  have a : ∀ y ∈ A, orbitIn A π y ∈ cycles A π := fun _ hy => mem_image_of_mem _ hy
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to a f)
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨y,_,rfl⟩ := mem_image.mp hC
  rw [orbit_fiber hi hm]

theorem count_lengths (hi : Injective π) (hm : ∀ z ∈ A, π z ∈ A) :
    ∑ C ∈ cycles A π, C.card = A.card := by
  simpa using (regroup hi hm (fun _ => (1:ℕ)))

theorem cut_sum (hi : Injective π) (hm : ∀ z ∈ A, π z ∈ A) (t : ℕ) :
    ∑ C ∈ (cycles A π).filter (fun C => t < C.card), C.card =
      (A.filter fun x => Long π x t).card := by
  have h := regroup hi hm (fun z => if Long π z t then (1:ℕ) else 0)
  rw [sum_boole, Nat.cast_id] at h
  rw [← h, sum_filter]
  refine sum_congr rfl fun C hc => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  have eq (z) (hz : z ∈ orbitIn A π x) : Long π z t ↔ t < (orbitIn A π x).card := by
    rw [← orbit_fiber hi hm x] at hz
    have hz' := mem_filter.mp hz
    rw [long_iff hi hm hz'.1,hz'.2]
  rw [sum_congr rfl (fun z hz => if_congr (eq z hz) rfl rfl)]
  split <;> simp

end Finite

abbrev Loc := Site 3
abbrev Bond3 := Edge 3
def loops (s : ℝ) (n : ℕ) (ω : Ω) : Finset (Finset Loc) :=
  cycles (sites 3 n) (box s n ω)

theorem box_inj (s : ℝ) (n : ℕ) (ω : Ω) : Injective (box s n ω) :=
  (permutation s n ω).1.1

theorem box_mem (s : ℝ) (n : ℕ) (ω : Ω) (x : Loc) (hx : x ∈ sites 3 n) :
    box s n ω x ∈ sites 3 n := by
  obtain ⟨p,a⟩ := permutation s n ω
  by_contra bad
  exact bad ((p.1 (a _ bad)).symm ▸ hx)

theorem loops_card (s : ℝ) (n : ℕ) (ω : Ω) :
    ∑ C ∈ loops s n ω, C.card = volumeN n :=
  (count_lengths (box_inj ..) (box_mem s n ω)).trans (size_eq n)

theorem long_compl (s : ℝ) (n t : ℕ) (ω : Ω) :
    longFraction n (box s n ω) t = 1 - fraction s n t ω := by
  let A := sites 3 n
  let π := box s n ω
  have eq : A.filter (fun x => Long π x t) =
      A.filter (fun x => ¬ (orbitIn A π x).card ≤ t) := by
    refine filter_congr fun x hx => ?_
    rw [long_iff (box_inj ..) (box_mem s n ω) hx,not_le]
  have v : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (sites_card_pos ..)
  change ((A.filter (fun x => Long π x t)).card:ℝ) / A.card =
    1 - ((A.filter (fun x => (orbitIn A π x).card ≤ t)).card:ℝ)/A.card
  rw [eq,eq_sub_iff_add_eq,← add_div,← Nat.cast_add,add_comm,card_filter_add_card_filter_not,
    div_self v.ne']

end PD3
