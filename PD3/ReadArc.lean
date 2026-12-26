module

public import PD3.ExitEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S : Type*} [DecidableEq S] [Fintype S]
  {π τ : Equiv.Perm S} {P U V : Finset S} {x y : S}


/-- Inputs read strictly before the first positive visit to Q. -/
def inputs (π : Equiv.Perm S) (Q : Finset S) (x : S) :=
  (range (lag π Q x+1)).image (fun k => π^[k] x)

def tip (π : Equiv.Perm S) (Q : Finset S) (x : S) :=
  π^[lag π Q x] (π x)

omit [Fintype S] in
theorem mem_inputs : x ∈ inputs π P x :=
  mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩

omit [Fintype S] in
theorem inputs_eq (a : Live π P x)
    (h : ∀ z ∈ inputs π P x, π z = τ z) :
    lag τ P x = lag π P x ∧ tip τ P x = tip π P x ∧ inputs τ P x = inputs π P x := by
  have e (k : ℕ) (hk : k ≤ lag π P x+1) : τ^[k] x = π^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih (by omega)]
      exact (h _ (mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩)).symm
  have r : tip τ P x ∈ P → lag π P x ≤ lag τ P x := by
    intro g
    by_contra! u
    apply not_le.mpr u
    apply lag_le
    rw [← iterate_succ_apply,← e _ (by omega)]
    exact g
  have b := a.mem
  rw [← iterate_succ_apply,← e _ le_rfl,iterate_succ_apply] at b
  have d : lag τ P x = lag π P x :=
    le_antisymm (lag_le b) (r (Live.mem (π := τ) ⟨_,b⟩))
  refine ⟨d,?_,?_⟩
  · rw [tip,tip,d,← iterate_succ_apply,← iterate_succ_apply,e _ le_rfl]
  rw [inputs,inputs,d]
  exact image_congr fun k hk => e k (mem_range.mp hk).le

omit [Fintype S] in
theorem tip_pin (a : Live π P x) : tip π P x ∈ P := a.mem

omit [Fintype S] in
theorem exit_tip (a : Live π P x) :
    Route.exit π P x = some (tip π P x) := ite_eq_left a

omit [Fintype S] in
theorem first_arrival {x : S} (a : Live π P x) (e : U ⊆ P) :
    Route.exit π U x = Route.arrival π U (tip π P x) := by
  by_cases b : π x ∈ P
  · rw [show tip π P x = π x from Option.some.inj ((exit_tip a).symm.trans (exit_pin b)),
      arrival_next]
  have t : tip π P x = tip π P (π x) := by
    simp only [tip,lag_succ a b,iterate_succ_apply]
  rw [t,exit_forward (mt (@e _) b),first_arrival ((live_forward b).mpr a) e]
termination_by lag π P x
decreasing_by rw [lag_succ a b]; omega

omit [Fintype S] in
theorem exit_enlarge {x : S} (b : x ∉ U) (c : Closed π U) (a : Live π P x) :
    Route.exit π (P ∪ U) x = Route.exit π P x := by
  have r : π x ∉ U := mt (c x).mp b
  by_cases e : π x ∈ P
  · rw [exit_pin (mem_union_left U e),exit_pin e]
  rw [exit_forward (show π x ∉ P ∪ U by simp [r,e]),exit_forward e,
    exit_enlarge r c ((live_forward e).mpr a)]
termination_by lag π P x
decreasing_by rw [lag_succ a e]; omega

theorem read_exit {Q : Finset S} (e : P ⊆ Q) (a : x ∈ P) :
    Route.exit π P x =
      Route.arrival π (P ∪ dead π P) (tip π Q x) := by
  have l := pin_live π a
  have k : Live π Q x := pin_live π (e a)
  rw [first_arrival k e]
  have u (j : ℕ) : Live π P (π^[j] x) := by
    induction j with
    | zero => exact l
    | succ j ih => rw [iterate_succ_apply',live_iff]; exact ih
  have v : Live π P (tip π Q x) := u (lag π Q x+1)
  have h : tip π Q x ∉ dead π P := fun b => mem_dead.mp b v
  simp only [arrival,mem_union,h,or_false,exit_enlarge h (closed_dead π P) v]

end Current

end PD3
