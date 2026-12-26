module

public import PD3.PeriodFlow

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace PeriodFlow

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (w : I → Bool)
  {U : Finset (I × X)} {P : Finset X} {x : X}


theorem dead_sum (P : Finset X) (F : I × X → ℝ) :
    ∑ z ∈ dead (wire C w) (pins C P), F z =
    ∑ x ∈ dead (turn C w) P, block C w F x := by
  rw [block_closed C w (closed_dead _ _),slice_dead]

theorem clear_iff_turn (P : Finset X) :
    Clear (wire C w) (pins C P) ↔ Clear (turn C w) P := by
  constructor
  · exact fun h x => (live_slice C w P x).mp (h _)
  intro h
  have a := dead_sum C w P (fun _ => 1)
  rw [clear_iff.mp h,sum_empty] at a
  rw [clear_iff]
  simpa using a

theorem clear_plus (P : Finset X) (x : X) :
    Clear (wire C w) (insert (t₀ C,x) (pins C P)) ↔ Clear (turn C w) (insert x P) := by
  rw [← clear_iff_turn C w]
  simp [pins,face]

theorem single_iff_turn (P : Finset X) :
    Single (wire C w) (pins C P) ↔ Single (turn C w) P := by
  by_cases b : Clear (turn C w) P
  · have h := (clear_iff_turn C w P).mpr b
    simp [Single,clear_iff.mp h,clear_iff.mp b]
  obtain ⟨x,hx⟩ := dead_nonempty b
  have d : ¬ Clear (wire C w) (pins C P) := mt (clear_iff_turn C w P).mp b
  have e : (t₀ C,x) ∈ dead (wire C w) (pins C P) := by
    rw [← in_slice,slice_dead]
    exact hx
  have k := clear_plus C w P x
  simpa only [insert_clear,b,d,hx,e,and_true,false_or] using k

/-- This is a statistic of one spatial permutation and the displacement
of each input over one whole period. -/
def weighted {Y : Type*} [DecidableEq Y] [Fintype Y] (π : Equiv.Perm Y)
    (P : Finset Y) (f : Y → ℝ) :=
  (if Clear π P then ∑ x ∈ P, tailFlow π P f x ^ 2 else 0) +
  2 * (if Single π P then (∑ x ∈ dead π P, f x) ^ 2 else 0)

theorem weighted_nonneg {Y : Type*} [DecidableEq Y] [Fintype Y] (π : Equiv.Perm Y)
    (P : Finset Y) (f : Y → ℝ) : 0 ≤ weighted π P f := by
  unfold weighted
  split_ifs <;> positivity

theorem weighted_project (P : Finset X) (g : I × X → I × X → ℝ) :
    weighted (turn C w) P (block C w (row C.circuit.wiring g w)) =
      arcPower C.circuit.wiring (pins C P) g w +
      2 * cyclePower C.circuit.wiring (pins C P) g w := by
  rw [weighted,← clear_iff_turn C w,← single_iff_turn C w,← arc_project,
    ← dead_sum C w P (row C.circuit.wiring g w)]
  rfl

variable (p : I → Law Bool)

theorem spatial_pin_bound {P : Finset X} (d : Grounded C.circuit.wiring p (pins C P))
    (h : ∀ i, 0 < (p i).mass false) (a : I → ℝ) :
    (joint p).E (fun w => weighted (turn C w) P
      (block C w (row C.circuit.wiring (GateCharge.spatial C.circuit a) w))) ≤
      (joint p).prob (fun w => Clear (turn C w) P) *
      ∑ i, 2 * ((p i).mass true / (p i).mass false) * (a i)^2 := by
  simp only [weighted_project,Law.add,Law.const_mul,← clear_iff_turn C _ P]
  exact GateCharge.pin_bound C.circuit p d h a

end PeriodFlow


end Current

end PD3
