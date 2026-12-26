module

public import PD3.Absorb

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (good : (G → Bool) → Prop)

/-- A test based on the existence of a favourable completion of the
revealed rows. In particular it never asks how the other gates route. -/
def Accept (U : Finset S) (w : G → Bool) : Prop :=
  ∃ v, 0 < (joint p).mass v ∧ good v ∧ dead (c.perm v) P = U ∧
    freeze c (exposed c U) v = freeze c (exposed c U) w

def selected (U : Finset S) (w : G → Bool) := ind (Accept c p P good U w)

omit [DecidableEq S] in
theorem selected_within (U : Finset S) :
    within (exposed c U) (selected c p P good U) := by
  intro w v
  unfold selected Accept
  rw [freeze_agree]

variable {c p P good} {w v : G → Bool} {U : Finset S}

theorem Accept.grounded (a : Accept c p P good U w) :
    Grounded (freeze c (exposed c U) w) p (P ∪ U) := by
  obtain ⟨v,h,_,rfl,e⟩ := a
  rw [← e]
  have g := accessible_actual (c := c) (P := P) h
  by_contra f
  rw [accessible,ind_false f] at g
  norm_num at g

omit [DecidableEq S] in
theorem accept_self (h : 0 < (joint p).mass w) (b : good w) :
    Accept c p P good (dead (c.perm w) P) w := ⟨w,h,b,rfl,rfl⟩

def SameCell (c : Wiring S G) (P : Finset S) (v w : G → Bool) : Prop :=
  dead (c.perm v) P = dead (c.perm w) P ∧
    freeze c (exposed c (dead (c.perm w) P)) v =
      freeze c (exposed c (dead (c.perm w) P)) w

omit [DecidableEq S] in
theorem Accept.witness (a : Accept c p P good (dead (c.perm w) P) w) :
    ∃ v, 0 < (joint p).mass v ∧ good v ∧ SameCell c P v w := by
  obtain ⟨v,h,b,e,d⟩ := a
  exact ⟨v,h,b,e,d⟩

variable (g : S → S → ℝ)

omit [DecidableEq S] in
theorem SameCell.row (a : SameCell c P v w) {z : S} (h : z ∈ dead (c.perm w) P) :
    c.perm v z = c.perm w z := by
  have e := congrArg (fun b : Wiring S G => b.perm w z) a.2
  change c.perm (blend _ v w) z = c.perm (blend _ w w) z at e
  simpa only [fixed_row c h] using e

omit [DecidableEq S] in
theorem SameCell.flow (a : SameCell c P v w) :
    deadFlow c P g v = deadFlow c P g w := by
  unfold deadFlow totalFlow
  rw [a.1]
  exact sum_congr rfl fun z h => congrArg (g z) (a.row h)

theorem SameCell.energy (p : G → Law Bool) (a : SameCell c P v w) :
    refEnergy c p P g v = refEnergy c p P g w := by
  unfold refEnergy remaining
  rw [a.1,a.2]

theorem SameCell.trace (p : G → Law Bool) (a : SameCell c P v w) :
    residualTrace c p P g (dead (c.perm v) P) v =
      residualTrace c p P g (dead (c.perm w) P) w := by
  unfold residualTrace
  rw [a.1,a.2]

end Current

end PD3
