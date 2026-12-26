module

public import PD3.PinArc

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin

variable {X : Type} [DecidableEq X] {A : Finset X} {π : X → X} {x : X} {p : ℝ} {j : ℕ}

theorem interiors (hi : Injective π) (hm : ∀ z ∈ A, π z ∈ A) (hx : x ∈ A)
    (hl : Long π x j) :
    interiorSites π x j ⊆ A ∧ (interiorSites π x j).card = j ∧
    x ∉ interiorSites π x j ∧ π^[j+1] x ∉ interiorSites π x j := by
  have a : Set.InjOn (fun k => π^[k+1] x) ↑(range (j+1)) := by
    intro i hi' k hk e
    dsimp only at e
    rw [iterate_succ_apply',iterate_succ_apply'] at e
    exact initial_inj hi hl hi' hk (hi e)
  refine ⟨image_subset_iff.mpr fun _ _ => iterate_mem hm hx _,?_,?_,?_⟩
  · rw [interiorSites,card_image_of_injOn (a.mono (coe_subset.mpr
      (range_mono (Nat.le_succ j)))),card_range]
  · intro h
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    exact hl k (mem_range.mp hk) e
  intro h
  obtain ⟨k,hk,e⟩ := mem_image.mp h
  have q := mem_range.mp hk
  exact q.ne (a (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e)

theorem force_pair (hp : p ∈ Set.Icc 0 1) (hx : x ∈ A) {y : X} (hy : y ∈ A)
    {B : Finset X} (hb : B ⊆ A) (a : x ∉ B) (b : y ∉ B) :
    random A p (fun P => ind (x ∈ P ∧ y ∈ P ∧ Disjoint B P)) =
      p * (if y = x then 1 else p) * (1-p)^B.card := by
  simp only [ind_and]
  rw [force hp hx]
  simp only [mem_insert,disjoint_insert_right,a,true_and,not_false_eq_true]
  by_cases e : y = x
  · simp [e,void_prob hp hb]
  simp only [e,false_or,ite_false]
  rw [force hp hy]
  simp only [disjoint_insert_right,b,not_false_eq_true,true_and,void_prob hp hb,mul_assoc]

theorem last_iff (hi : Injective π) (hm : ∀ z ∈ A, π z ∈ A) (hx : x ∈ A)
    (hl : Long π x j) :
    π^[j+1] x = x ↔ (orbitIn A π x).card = j+1 := by
  constructor
  · intro e
    exact le_antisymm (short_card _ _ _ _ fun h => h j (by omega) e)
      ((long_iff hi hm hx j).mp hl)
  intro e
  rw [← e]
  exact first_lap hi hm hx

def weight (p : ℝ) (len j : ℕ) :=
  (if j < len then p^2*(1-p)^j else 0) +
    if len = j+1 then p*(1-p)^len else 0

theorem arc_prob (hp : p ∈ Set.Icc 0 1)
    (hi : Injective π) (hm : ∀ z ∈ A, π z ∈ A) (hx : x ∈ A) (j : ℕ) :
    random A p (fun P => ind (arc π x j P)) = weight p (orbitIn A π x).card j := by
  by_cases hl : Long π x j
  · obtain ⟨hb,e,a,b⟩ := interiors hi hm hx hl
    unfold arc
    rw [force_pair hp hx (iterate_mem hm hx (j+1)) hb a b,e,weight,
      ite_eq_left ((long_iff hi hm hx j).mp hl)]
    simp only [last_iff hi hm hx hl]
    by_cases z : (orbitIn A π x).card = j+1
    · rw [ite_eq_left z,ite_eq_left z,z,pow_succ]
      ring
    rw [ite_eq_right z,ite_eq_right z]
    ring
  have e (P : Finset X) : ind (arc π x j P) = 0 := ind_false (fun a => hl (arc_long a))
  have b := not_lt.mp (mt (long_iff hi hm hx j).mpr hl)
  simp only [e,random_const,weight,ite_eq_right (show ¬ j < (orbitIn A π x).card by omega),
    ite_eq_right (show ¬ (orbitIn A π x).card = j+1 by omega),zero_add]

theorem weight_bounds (hp : p ∈ Set.Icc 0 1) (l j : ℕ) :
    0 ≤ weight p l j ∧ weight p l j ≤ p*(1-p)^j := by
  have a := hp.1
  have b := sub_nonneg.mpr hp.2
  unfold weight
  by_cases e : l = j+1
  · rw [e,ite_eq_left (Nat.lt_succ_self j),ite_eq_left rfl,pow_succ (1-p) j]
    exact ⟨by positivity,by apply le_of_eq; ring⟩
  rw [ite_eq_right e,add_zero]
  split
  · exact ⟨by positivity,mul_le_mul_of_nonneg_right (pow_le_of_le_one a hp.2 (by decide))
      (by positivity)⟩
  exact ⟨le_rfl,by positivity⟩

end Pin

end PD3
