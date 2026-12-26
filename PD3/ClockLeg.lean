module

public import PD3.WordTransfer

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots
set_option synthInstance.maxSize 512
variable {s : ℝ} {n : ℕ}

open Current Current.PeriodFlow

section
variable {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
  (C : Schedule I X) (w : I → Bool) (F : I × X → ℝ)

def readLeg : List I → X → ℝ
  | [],_ => 0
  | i::l,x => F (i,x) + readLeg l (C.circuit.action w i x)

theorem trace_leg (j : ℕ) (i : I) (x : X) :
    (∑ k ∈ range j, F ((wire C w)^[k] (i,x))) =
      readLeg C w F (trace C.circuit.next i j) x := by
  induction j generalizing i x with
  | zero => simp [readLeg]
  | succ j ih =>
    rw [sum_range_succ',trace_cons,readLeg,add_comm]
    simp only [iterate_zero_apply,iterate_succ_apply,wire,Circuit.perm_mk]
    exact congrArg (F (i,x) + ·) (ih _ _)

theorem block_list (x : X) :
    PeriodFlow.block C w F x = readLeg C w F C.order x := by
  rw [PeriodFlow.block,trace_leg]
  exact congrArg (fun l => readLeg C w F l x) C.first_tour

end

abbrev table (n : ℕ) (s : ℝ) (m : ℕ) := clockSchedule 3 n s m (by decide)

def direction (d : Fin 3) {m : ℕ} (i : Indices 3 n s m) := ind (i.2.1.val.2 = d)
def chargeAt (n : ℕ) (s : ℝ) (m : ℕ) (d : Fin 3) :=
  GateCharge.spatial (table n s m).circuit (direction d)

variable {m : ℕ}
theorem active_jump (d : Fin 3) (i : Indices 3 n s m) (x : Point 3 n) :
    chargeAt n s m d (i,x) ((table n s m).circuit.next i,
      Equiv.swap (bond i.2.1).x (bond i.2.1).y x) = (jump n i.2.1.val x.val d : ℝ) := by
  let e := i.2.1
  have t : (table n s m).circuit.edge i = bond e := rfl
  have b : (step e.val.2 d:ℝ) = ind (e.val.2 = d) := by simp [step,ind,eq_comm]
  have g : (x.val = e.val.1) ↔ x = (bond e).x := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have r : (x.val = endpoint n e.val) ↔ x = (bond e).y := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  change GateCharge.weight (table n s m).circuit 0 (direction d) (i,x) ((table n s m).circuit.next i,Equiv.swap (bond e).x (bond e).y x) =
    (jump n e.val x.val d : ℝ)
  simp only [GateCharge.weight,GateCharge.signed,t,jump,g,r,Pi.sub_apply]
  by_cases h : x = (bond e).x
  · rw [h]
    simp [(bond e).ne,b,direction,show i.2.1 = e from rfl]
  by_cases k : x = (bond e).y
  · rw [k]
    simp [(bond e).ne.symm,b,direction,show i.2.1 = e from rfl]
  simp [h,k]

theorem read_lift (d : Fin 3) (w : Indices 3 n s m → Bool)
    (l : List (Indices 3 n s m)) (x : Point 3 n) :
    readLeg (table n s m) w
        (row (table n s m).circuit.wiring (chargeAt n s m d) w) l x =
      (wordLift n ((l.filter w).map (fun i => i.2.1.val)) x.val d : ℝ) := by
  let C := (table n s m).circuit
  induction l generalizing x with
  | nil => simp [readLeg,wordLift]
  | cons i l ih =>
    rw [readLeg,ih]
    have h : C.edge i = bond i.2.1 := rfl
    change chargeAt _ _ _ _ (i,x) (C.next i,C.action w i x) +
      (wordLift n _ (C.action w i x).val d:ℝ) = _
    cases e : w i
    · simp [Circuit.action,e,chargeAt,GateCharge.spatial,GateCharge.weight,GateCharge.signed]
    simp only [Circuit.action,e,↓reduceIte,h,spatial_swap,List.filter_cons_of_pos,
      List.map_cons,wordLift,Pi.add_apply,Int.cast_add]
    exact congrArg (· + _) (active_jump d i x)

theorem block_lift (d : Fin 3) (w : Indices 3 n s m → Bool) :
    PeriodFlow.block (table n s m) w
        (row (table n s m).circuit.wiring (chargeAt n s m d) w) =
      fun x => (wordLift n (concatenate s (approx s (bonds 3 n) m w)) x.val d : ℝ) := by
  funext x
  rw [block_list,read_lift,serial_read]
  rfl

end MeshLift


end PD3
