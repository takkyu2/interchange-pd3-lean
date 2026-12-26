module

public import PD3.ResolUnbias
public import PD3.SpatialPin

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3


open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Rewind
open Current Current.PeriodFlow

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

abbrev Letter (X : Type) := Bond X × ℝ

def step (e : Letter X) := Equiv.swap e.1.x e.1.y
def signed (e : Letter X) := GateCharge.signed e.1 e.2

def motion : List (Letter X) → Equiv.Perm X
  | [] => Equiv.refl X
  | e::l => (step e).trans (motion l)

def charge : List (Letter X) → X → ℝ
  | [],_ => 0
  | e::l,x => signed e x + charge l (step e x)

omit [Fintype X] in
theorem step_opposite (e : Letter X) (x : X) : signed e (step e x) = -signed e x := by
  by_cases i : x = e.1.x
  · simp [i,step,signed,GateCharge.signed,e.1.ne.symm]
  by_cases j : x = e.1.y
  · simp [j,step,signed,GateCharge.signed,e.1.ne.symm]
  simp [step,signed,GateCharge.signed,Equiv.swap_apply_of_ne_of_ne i j,i,j]

omit [Fintype X] in
theorem concat (l m : List (Letter X)) (x : X) :
    motion (l ++ m) x = motion m (motion l x) ∧
    charge (l ++ m) x = charge l x + charge m (motion l x) := by
  induction l generalizing x with
  | nil => simp [motion,charge]
  | cons e l ih =>
    obtain ⟨p,q⟩ := ih (step e x)
    simp [motion,charge,p,q,add_assoc]

omit [Fintype X] in
theorem reverse_eval (l : List (Letter X)) (x : X) :
    motion l.reverse (motion l x) = x ∧ charge l.reverse (motion l x) = -charge l x := by
  induction l generalizing x with
  | nil => simp [motion,charge]
  | cons e l ih =>
    obtain ⟨p,q⟩ := ih (step e x)
    rw [List.reverse_cons,(concat _ _ _).1,(concat _ _ _).2]
    simp only [motion,charge,Equiv.trans_apply,Equiv.refl_apply,p,q,add_zero,step_opposite]
    simp [step,add_comm]

omit [Fintype X] in
theorem reverse_motion (l : List (Letter X)) : motion l.reverse = (motion l).symm := by
  ext y
  obtain ⟨x,rfl⟩ := (motion l).surjective y
  exact (reverse_eval _ _).1.trans ((motion l).symm_apply_apply _).symm

def closedCharge (P : Finset X) (l : List (Letter X)) :=
  ∑ x ∈ dead (motion l) P, charge l x

theorem dead_symm (π : Equiv.Perm X) (P : Finset X) : dead π.symm P = dead π P :=
  Subset.antisymm
    ((closed_dead π.symm P).inverse.sub_dead (dead_disjoint ..))
    ((closed_dead π P).inverse.sub_dead (dead_disjoint ..))

theorem reverse_charge (P : Finset X) (l : List (Letter X)) :
    closedCharge P l.reverse = -closedCharge P l := by
  rw [closedCharge,closedCharge,reverse_motion,dead_symm,
    ← (closed_dead (motion l) P).sum (charge l.reverse),← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => (reverse_eval ..).2

end Rewind
end Gap

end PD3
