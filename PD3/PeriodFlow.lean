module

public import PD3.ForcedCharge
public import PD3.SliceArc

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


abbrev wire := C.circuit.perm w
abbrev t₀ := C.circuit.first
abbrev pins (P : Finset X) := face (t₀ C) P

def block (F : I × X → ℝ) (x : X) :=
  ∑ k ∈ range (Fintype.card I), F ((wire C w)^[k] (t₀ C,x))

omit [Fintype X] in
theorem block_repeat (F : I × X → ℝ) (x : X) (n : ℕ) :
    (∑ k ∈ range (Fintype.card I * n), F ((wire C w)^[k] (t₀ C,x))) =
    ∑ j ∈ range n, block C w F ((C.spatial w)^[j] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [add_comm,iterate_add_apply]
    exact congrArg (fun z => F ((wire C w)^[j] z)) (C.repeat_period w n x)

theorem block_arc (F : I × X → ℝ) (b : x ∈ P) :
    tailFlow (wire C w) (pins C P) F (t₀ C,x) =
      tailFlow (turn C w) P (block C w F) x := by
  rw [tailFlow,lag_time C w b]
  exact block_repeat C w F x _

theorem arc_project (P : Finset X) (g : I × X → I × X → ℝ) :
    arcSum (wire C w) (pins C P) g =
      ∑ x ∈ P, tailFlow (turn C w) P (block C w (row C.circuit.wiring g w)) x ^ 2 := by
  rw [arcSum,pins,face,sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  exact sum_congr rfl fun x hx => congrArg (· ^ 2) (block_arc C w _ hx)

omit [Fintype X] [DecidableEq X] in
theorem clock_sum (f : I → ℝ) :
    (∑ j ∈ range (Fintype.card I), f (C.circuit.next^[j] (t₀ C))) = ∑ i, f i := by
  let t := fun j : Fin (Fintype.card I) => C.circuit.next^[j.val] (t₀ C)
  have e : Bijective t := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun i => ?_,by simp⟩
    obtain ⟨j,h,r⟩ := C.circuit.reaches (t₀ C) i
    exact ⟨⟨j,h⟩,r⟩
  rw [sum_range]
  exact Equiv.sum_comp (Equiv.ofBijective t e) f

theorem sum_block (F : I × X → ℝ) : (∑ x, block C w F x) = ∑ z, F z := by
  rw [Fintype.sum_prod_type,← clock_sum C (fun i => ∑ x, F (i,x))]
  unfold block
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let t := fun x => ((wire C w)^[j] (t₀ C,x)).2
  have a (x : X) : (wire C w)^[j] (t₀ C,x) = (C.circuit.next^[j] (t₀ C),t x) := by
    refine Prod.ext ?_ rfl
    rw [wire,C.follow]
  have b : Injective t := by
    intro x y h
    have k := (a x).trans ((congrArg (fun z => (_,z)) h).trans (a y).symm)
    exact (Prod.mk.inj ((wire C w).injective.iterate j k)).2
  let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp b)
  exact (sum_congr rfl fun x _ => congrArg F (a x)).trans
    (Equiv.sum_comp σ (fun x => F (C.circuit.next^[j] (t₀ C),x)))

theorem block_closed (h : Closed (wire C w) U) (F : I × X → ℝ) :
    ∑ z ∈ U, F z = ∑ x ∈ slice (t₀ C) U, block C w F x := by
  have e (x : X) (j : ℕ) : (wire C w)^[j] (t₀ C,x) ∈ U ↔ x ∈ slice (t₀ C) U := by
    rw [in_slice]
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply',h,ih]
  have s (x : X) :
      block C w (fun z => if z ∈ U then F z else 0) x =
      if x ∈ slice (t₀ C) U then block C w F x else 0 := by
    by_cases d : x ∈ slice (t₀ C) U <;> simp [block,e,d]
  have k := sum_block C w (fun z => if z ∈ U then F z else 0)
  simp only [s,← sum_filter,filter_mem_eq_inter,univ_inter] at k
  exact k.symm

end PeriodFlow


end Current

end PD3
