module

public import PD3.Orbits
public import PD3.Variance

/-! One gate can change the cutoff classification only at sites that
reach one of its two affected inputs within the specified number of periods. -/

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

def disagree (f g : X → X) : Finset X := univ.filter fun x => f x ≠ g x

omit [DecidableEq I] [Fintype X] in
theorem sweep_inj (C : Circuit I X) (w : I → Bool) (l : List I) :
    Injective (fun x => l.foldl (fun y i => C.action w i y) x) := by
  induction l with
  | nil => exact injective_id
  | cons i l ih => exact ih.comp (C.action w i).injective

omit [DecidableEq I] [Fintype X] in
theorem sweep_same (C : Circuit I X) (w v : I → Bool) (l : List I)
    (e : ∀ i ∈ l, w i = v i) (x : X) :
    l.foldl (fun y i => C.action w i y) x = l.foldl (fun y i => C.action v i y) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,List.foldl_cons,ih (fun j hj => e j (List.mem_cons_of_mem _ hj))]
    rw [show C.action w i = C.action v i by simp [Circuit.action,e i (by simp)]]

theorem two_inputs (S : Schedule I X) (w : I → Bool) (i : I) (a b : Bool) :
    (disagree (S.spatial (update w i a)) (S.spatial (update w i b))).card ≤ 2 := by
  let C := S.circuit
  obtain ⟨l,r,h⟩ := List.append_of_mem (S.all i)
  have nd := S.nodup
  rw [h,List.nodup_append,List.nodup_cons] at nd
  have hl : i ∉ l := fun hi => nd.2.2 i hi i (List.mem_cons_self ..) rfl
  have hr : i ∉ r := nd.2.1.1
  let before := fun x => l.foldl (fun y j => C.action w j y) x
  let T : Finset X := {(C.edge i).x, (C.edge i).y}
  have small : T.card ≤ 2 := (card_insert_le ..).trans (by simp)
  apply le_trans _ small
  apply card_le_card_of_injOn before _ (sweep_inj C w l).injOn
  intro x hx
  by_contra he
  have u (c : Bool) : S.spatial (update w i c) x =
      r.foldl (fun y j => C.action w j y) (before x) := by
    unfold Schedule.spatial
    rw [h,List.foldl_append,List.foldl_cons]
    have left (j) (hj : j ∈ l) : update w i c j = w j :=
      update_of_ne (show j ≠ i from fun e => hl (e ▸ hj)) ..
    have right (j) (hj : j ∈ r) : update w i c j = w j :=
      update_of_ne (show j ≠ i from fun e => hr (e ▸ hj)) ..
    have ef : C.action (update w i c) i (before x) = before x := by
      have hx' : before x ≠ (C.edge i).x ∧ before x ≠ (C.edge i).y := by
        simpa [T] using he
      rw [Circuit.action]
      split
      · exact Equiv.swap_apply_of_ne_of_ne hx'.1 hx'.2
      rfl
    rw [sweep_same S.circuit _ w l left,sweep_same S.circuit _ w r right]
    exact congrArg (fun y => r.foldl (fun z j => C.action w j z) y) ef
  exact (mem_filter.mp hx).2 ((u a).trans (u b).symm)

theorem short_change (f g : X → X) (hf : Injective f) (t : ℕ)
    (h : (disagree f g).card ≤ 2) :
    shortMass univ f t - shortMass univ g t ≤ 2 * (t:ℝ) / vol X := by
  let D := disagree f g
  let A (i : ℕ) := univ.filter fun x => f^[i] x ∈ D
  let B := (range t).biUnion A
  have hb : B.card ≤ t * 2 := by
    refine card_biUnion_le.trans ?_
    have u (i : ℕ) (_ : i ∈ range t) : (A i).card ≤ 2 :=
      (card_le_card_of_injOn (f^[i]) (fun x hx => (mem_filter.mp hx).2)
        (hf.iterate i).injOn).trans h
    simpa using sum_le_sum u
  let S (k : X → X) := univ.filter fun x => (orbitIn univ k x).card ≤ t
  have inc : S f ⊆ S g ∪ B := by
    intro x hx
    rw [mem_union]
    apply or_iff_not_imp_right.mpr
    intro hB
    have eq (j : ℕ) (hj : j ≤ t) : f^[j] x = g^[j] x := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have e : f (f^[j] x) = g (f^[j] x) := by
          by_contra ne
          exact hB (mem_biUnion.mpr ⟨j,mem_range.mpr hj,
            mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,ne⟩⟩⟩)
        rw [iterate_succ_apply',iterate_succ_apply',e,ih (by omega)]
    refine mem_filter.mpr ⟨mem_univ _,short_card _ _ _ _ ?_⟩
    intro e
    have a : Long f x t := fun i hi => by rw [eq _ hi]; exact e i hi
    exact not_lt_of_ge (mem_filter.mp hx).2
      ((long_iff hf (fun _ _ => mem_univ _) (mem_univ x) t).mp a)
  have j : (S f).card ≤ (S g).card + t * 2 :=
    (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))
  have e : ((S f).card:ℝ) ≤ (S g).card + (t:ℝ)*2 := by exact_mod_cast j
  unfold shortMass vol
  rw [card_univ,← sub_div]
  exact div_le_div_of_nonneg_right
    (show ((S f).card:ℝ) - (S g).card ≤ 2 * t by linarith) (by positivity)

theorem schedule_change (S : Schedule I X) (p : I → Law Bool) (t : ℕ) :
    ChangesBy ((S.circuit.deck p).smallFraction t) (2 * (t:ℝ) / vol X) := by
  have eq (w) : (S.circuit.deck p).smallFraction t w = shortMass univ (S.spatial w) t := by
    simp [Deck.smallFraction, PD3.companions_eq, shortMass, vol]
  intro w i a b
  rw [eq,eq]
  have inj (v) : Injective (S.spatial v) := sweep_inj S.circuit v S.order
  exact abs_sub_le_iff.mpr
    ⟨short_change _ _ (inj _) t (two_inputs S w i a b),
     short_change _ _ (inj _) t (two_inputs S w i b a)⟩
end PD3
