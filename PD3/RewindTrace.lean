module

public import PD3.RewindWord

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Rewind
open Current Current.PeriodFlow

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

variable (S : Schedule I X) (w : I → Bool) (f : I → ℝ)

def letters (l : List I) : List (Letter X) :=
  (l.filter w).map fun i => (S.edge i,f i)

omit [Fintype X] in
theorem letters_end (l : List I) (x : X) :
    motion (letters S w f l) x =
      l.foldl (fun y i => S.circuit.action w i y) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    cases e : w i <;>
      simp [letters,e,motion,Circuit.action,step,show S.circuit.edge i = S.edge i from rfl] <;>
      exact ih _

theorem at_end : motion (letters S w f S.order) = turn S w := by
  ext x
  exact letters_end S w f S.order x

omit [Fintype X] in
theorem trace_charge (n : ℕ) (i : I) (x : X) :
    (∑ j ∈ range n, row S.circuit.wiring (GateCharge.spatial S.circuit f) w
      ((wire S w)^[j] (i,x))) =
    charge (letters S w f (trace S.circuit.next i n)) x := by
  induction n generalizing i x with
  | zero => simp [charge,letters]
  | succ n ih =>
    rw [sum_range_succ',trace_cons,add_comm]
    simp only [iterate_zero_apply,iterate_succ_apply,wire,Circuit.perm_mk]
    rw [ih]
    change GateCharge.spatial S.circuit f (i,x) (S.circuit.next i,S.circuit.action w i x) +
      charge _ (S.circuit.action w i x) = _
    by_cases c : (S.edge i).Touch x
    · rcases c with rfl|rfl <;> cases e : w i <;>
        simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,Circuit.action,e,
          show S.circuit.edge i = S.edge i from rfl,letters,charge,step,signed,
          (S.edge i).ne,(S.edge i).ne.symm]
    have y := not_or.mp c
    cases e : w i <;> simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,Circuit.action,e,
      show S.circuit.edge i = S.edge i from rfl,letters,charge,step,signed,y.1,y.2,
      Equiv.swap_apply_of_ne_of_ne y.1 y.2]

omit [Fintype X] in
theorem charge_block (x : X) :
    block S w (row S.circuit.wiring (GateCharge.spatial S.circuit f) w) x =
      charge (letters S w f S.order) x := by
  rw [block,trace_charge]
  exact congrArg (fun l => charge (letters S w f l) x) S.first_tour

theorem charge_total (P : Finset X) :
    deadFlow S.circuit.wiring (PeriodFlow.pins S P) (GateCharge.spatial S.circuit f) w =
      closedCharge P (letters S w f S.order) := by
  rw [closedCharge,at_end]
  apply (dead_sum S w P (row S.circuit.wiring (GateCharge.spatial S.circuit f) w)).trans
  exact sum_congr rfl fun x _ => charge_block S w f x

theorem signed_total (D : Probe I X) (φ : X → ℝ) :
    (D.wired w).signed f φ =
      closedCharge (insert D.x D.A)
        (letters D.C w (D.weightedField f φ) D.C.order) :=
  charge_total D.C w (D.weightedField f φ) _

end Rewind
end Gap

end PD3
