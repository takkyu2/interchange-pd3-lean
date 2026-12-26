module

public import PD3.ScheduleGap
public import PD3.CenterChart

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)
  {x : X} {t : ℕ} {U A B : Finset X} {w v : I → Bool}

/-- The weight may use the initial t iterates including the last endpoint. -/
def Initial (x : X) (t : ℕ) (F : (I → Bool) → ℝ) :=
  ∀ v w, (∀ j ≤ t, (C.spatial v)^[j] x = (C.spatial w)^[j] x) → F v = F w

/-- Enlarge a deterministic neighborhood by the first t departure sites. -/
def region (x : X) (t : ℕ) (U : Finset X) (w : I → Bool) :=
  U ∪ (range t).image fun j => (C.spatial w)^[j] x

omit [Fintype X] in
theorem region_card (x : X) (t : ℕ) (U : Finset X) (w : I → Bool) :
    (region C x t U w).card ≤ U.card + t :=
  (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans_eq (card_range _)) _)

omit [Fintype X] in
theorem region_eq (U : Finset X)
    (e : ∀ j ≤ t, (C.spatial v)^[j] x = (C.spatial w)^[j] x) :
    region C x t U v = region C x t U w := by
  unfold region
  rw [image_congr (s := range t) (g := fun j => (C.spatial w)^[j] x)
    (fun j hj => e j (mem_range.mp hj).le)]

theorem seen_initial (P : Finset X) {Q : Finset (I × X)}
    (a : root C x ∈ Q)
    (f : Current.observeArc C.circuit.wiring (face C.circuit.first P) Q (root C x) v =
      Current.observeArc C.circuit.wiring (face C.circuit.first P) Q (root C x) w)
    {m : ℕ} (h : m ≤ lag (C.circuit.perm w) Q (root C x) + 1) :
    (C.circuit.perm v)^[m] (root C x) = (C.circuit.perm w)^[m] (root C x) := by
  have b := (((Current.read_fiber C.circuit.wiring (face C.circuit.first P) a w) v).mp f).1
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih (by omega)]
    have j : (C.circuit.perm w)^[m] (root C x) ∈ Current.inputs (C.circuit.perm w) Q (root C x) :=
      mem_image.mpr ⟨m,mem_range.mpr h,rfl⟩
    exact Current.output_eq C.circuit.wiring _ v w fun i hi =>
      b i ((Current.exposed_iff ..).mpr ⟨_,mem_union_right _ j,hi⟩)

theorem reach_prefix (h : B = region C x t U w)
    (d : tip C A B x w ∉ pins C A x) :
    Fintype.card I * t ≤ lag (C.circuit.perm w) (stop C A B x) (root C x) + 1 := by
  have z := far C A B x w d
  let u := tip C A B x w
  have v : (C.circuit.perm w)^[lag (C.circuit.perm w) (stop C A B x) (root C x)+1]
      (root C x) = (C.circuit.first,u.2) := by
    change u = _
    exact Prod.ext z.1 rfl
  obtain ⟨i,j,e⟩ := first_phase C w v
  rw [j]
  refine Nat.mul_le_mul_left _ (le_of_not_gt fun a => z.2 ?_)
  change u.2 ∈ B
  rw [h]
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr a,e⟩)

end Gap

end PD3
