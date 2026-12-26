module

public import PD3.PayCell

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
open Current
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)
  {r x : X} {t l i a M : ℕ} {U A B : Finset X} {w v : I → Bool}

/-- Departure sites of a path. If the last leg closes the orbit, the
return to its starting site is not counted a second time. -/
def departures {X : Type} [DecidableEq X] (r : X) (m : ℕ) (f : X → X) :=
  (range m).image fun j => f^[j] r

def linked {X : Type} (r x : X) (a t l M : ℕ) (f : X → X) :=
  ∃ i : ℕ, a + t < i ∧ i + l ≤ M ∧ f^[i] r = x ∧
    Set.InjOn (fun j => f^[j] r) ↑(range (i+l))

def crossingSites (r x : X) (a t l M : ℕ) (f : X → X) :=
  if h : linked r x a t l M f then departures r (h.choose+l) f else ∅

omit [Fintype X] in
theorem crossing_size (r x : X) (a t l M : ℕ) (f : X → X) :
    0 < (crossingSites r x a t l M f).card ∧ (crossingSites r x a t l M f).card ≤ M ↔
      linked r x a t l M f := by
  unfold crossingSites
  split
  next h =>
    obtain ⟨u,v,_,q⟩ := h.choose_spec
    rw [departures,card_image_of_injOn q,card_range]
    exact iff_of_true ⟨by omega,v⟩ h
  next h => simp [h]

theorem source_lag {π : Equiv.Perm X} (hi : 0 < i) (hl : 0 < l) (e : π^[i] r = x)
    (g : Set.InjOn (fun j => π^[j] r) ↑(range (i+l)))
    (d : Disjoint (departures r (i+l) π) A) :
    lag π (insert x (insert r A)) r + 1 = i := by
  let P := insert x (insert r A)
  have b : r ∈ P := by simp [P]
  have k : lag π P r + 1 ≤ i := by
    have e₁ : π^[i-1] (π r) ∈ P := by
      rw [← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel hi,e]
      exact mem_insert_self ..
    exact (Nat.succ_le_succ (lag_le e₁)).trans_eq (Nat.sub_add_cancel hi)
  let j := lag π P r + 1
  have y : π^[j] r ∈ P := (pin_live π b).mem
  have u : j ≤ i := k
  have v : j ∈ range (i+l) := mem_range.mpr (by omega)
  rcases mem_insert.mp y with z|z
  · exact g v (mem_range.mpr (by omega)) (z.trans e.symm)
  rcases mem_insert.mp z with z|z
  · have a : j = 0 := g v (mem_range.mpr (by omega)) z
    exact False.elim (Nat.succ_ne_zero _ a)
  exact False.elim (disjoint_left.mp d (mem_image.mpr ⟨_,v,rfl⟩) z)

theorem target_lag {π : Equiv.Perm X} (hi : 0 < i) (hl : 0 < l) (e : π^[i] r = x)
    (g : Set.InjOn (fun j => π^[j] r) ↑(range (i+l)))
    (d : Disjoint (departures r (i+l) π) A) :
    l ≤ lag π (insert x (insert r A)) x + 1 := by
  let P := insert x (insert r A)
  let j := lag π P x + 1
  by_contra! m
  have p : 0 < j := Nat.succ_pos _
  have u : j < l := m
  have v : i+j ∈ range (i+l) := mem_range.mpr (by omega)
  have y : π^[i+j] r ∈ P := by
    rw [add_comm,iterate_add_apply,e]
    exact (pin_live π (mem_insert_self ..)).mem
  rcases mem_insert.mp y with z|z
  · have a : i+j = i := g v (mem_range.mpr (by omega)) (z.trans e.symm)
    omega
  rcases mem_insert.mp z with z|z
  · have a : i+j = 0 := g v (mem_range.mpr (by omega)) z
    omega
  exact (disjoint_left.mp d (mem_image.mpr ⟨_,v,rfl⟩) z).elim

end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
open Current
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)
  {r x : X} {t l i a M : ℕ} {U A B : Finset X} {w v : I → Bool}

theorem free_tip (hi : B.card < i) (hr : r ∈ B)
    (g : Set.InjOn (fun j => (C.spatial w)^[j] r) ↑(range i))
    (h : lag (C.circuit.perm w) (pins C (insert r A) x) (root C r) + 1 =
      Fintype.card I * i) :
    (Crossing.mk C p A B r x w).z ∉ pins C (insert r A) x := by
  let D := Crossing.mk C p A B r x w
  have b : ¬departures r i (C.spatial w) ⊆ B := by
    intro s
    have k := card_le_card s
    rw [departures,card_image_of_injOn g,card_range] at k
    exact not_le.mpr hi k
  obtain ⟨_,hz,out⟩ := not_subset.mp b
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have jp : 0 < j := Nat.pos_of_ne_zero (fun z => by rw [z] at out; exact out hr)
  have n : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨C.circuit.first⟩
  have q : 0 < Fintype.card I * j := Nat.mul_pos n jp
  have u : (C.circuit.perm w)^[Fintype.card I * j - 1] (C.circuit.perm w D.o) ∈ D.Q := by
    rw [← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel q]
    change (C.circuit.perm w)^[Fintype.card I * j] (C.circuit.first,r) ∈ D.Q
    rw [C.repeat_period]
    exact mem_union_right _ ((in_face ..).mpr ⟨rfl,mem_compl.mpr out⟩)
  have m := (Nat.succ_le_succ (lag_le u)).trans_eq (Nat.sub_add_cancel q)
  intro f
  apply not_le.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) n)
  rw [← h]
  exact (Nat.succ_le_succ (lag_le (π := C.circuit.perm w) (P := D.P) (x := D.o)
    (k := lag (C.circuit.perm w) D.Q D.o) f)).trans m

theorem link_avoids (ht : 0 < t) (hl : 0 < l) (hu : U.card ≤ a)
    (h : linked r x a t l M (C.spatial w))
    (d : Disjoint (crossingSites r x a t l M (C.spatial w)) A) :
    takeTwo C p r x t l U A (region C r t U w) w ∧
      Route.exit (C.circuit.perm w) (pins C (insert r A) x) (root C r) =
        some (root C x) := by
  rw [crossingSites,dite_eq_left h] at d
  let i := h.choose
  obtain ⟨u,v,e,g⟩ := h.choose_spec
  have hi : 0 < i := Nat.zero_lt_of_lt u
  let P := insert x (insert r A)
  have b : r ∈ P := by simp [P]
  have f : lag (C.circuit.perm w) (pins C (insert r A) x) (root C r)+1 =
      Fintype.card I * i :=
    (lag_time C w b).trans (congrArg (Fintype.card I * ·)
      (source_lag (π := turn C w) hi hl e g d))
  constructor
  · have xA : x ∉ A := Finset.disjoint_left.mp d
      (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_add_of_pos_right hl),e⟩)
    have rA : r ∉ A := Finset.disjoint_left.mp d
      (mem_image.mpr ⟨0,mem_range.mpr (hi.trans_le (Nat.le_add_right ..)),rfl⟩)
    refine ⟨rfl,xA,rA,free_tip C p ((region_card C r t U w).trans_lt
      ((Nat.add_le_add_right hu t).trans_lt u)) ?_ ?_ f,?_⟩
    · exact mem_union_right _ (mem_image.mpr ⟨0,mem_range.mpr ht,rfl⟩)
    · exact g.mono (range_mono (Nat.le_add_right ..))
    exact (Nat.mul_le_mul_left _ (target_lag (π := turn C w) hi hl e g d)).trans_eq
      (lag_time C w (mem_insert_self x (insert r A))).symm
  rw [exit_tip (pin_live _ (show root C r ∈ pins C (insert r A) x by simp [pins,root])),
    Current.tip,← iterate_succ_apply,Nat.succ_eq_add_one,f,root,C.repeat_period,
    show (C.spatial w)^[i] r = x from e]
  rfl

end Gap

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
open Current
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)
  {r x : X} {t l i a M : ℕ} {U A B : Finset X} {w v : I → Bool}

theorem pair_avoid {H : (I → Bool) → ℝ} (ht : 0 < t) (hl : 0 < l) (hu : U.card ≤ a)
    (h : TwoInitial C r x t l H) (p₀ : ∀ w, 0 ≤ H w) (A : Finset X) (M : ℕ) :
    (joint p).E (fun w => H w *
      ind (0 < (crossingSites r x a t l M (C.spatial w)).card ∧
        Disjoint (crossingSites r x a t l M (C.spatial w)) A)) ≤
    (joint p).E (fun w => H w * (Crossing.mk C p A (region C r t U w) r x w).pay) := by
  refine le_trans ((joint p).mono ?_) (pay_single C p h p₀ U A)
  intro w
  rw [mul_assoc,← ind_and]
  refine mul_le_mul_of_nonneg_left (ind_mono ?_) (p₀ w)
  rintro ⟨v,d⟩
  have z : linked r x a t l M (C.spatial w) := by
    by_contra y
    simp [crossingSites,y] at v
  exact link_avoids C p ht hl hu z d

end Gap

end PD3
