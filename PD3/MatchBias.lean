module

public import PD3.MatchStamp
public import PD3.CorrectCost
public import PD3.ResolWire

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Sync

open Toth34 Toth34.Readers Toth34.Route Current
variable {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {z : I × X} (f : I → ℝ) {h : I → Bool} {p : ℝ} {i : I} {x : X}

theorem bare_iff (w : I → Bool) (z : I × X) :
    D.bare.perm w z ∈ D.unmarked ↔ z ∈ D.unmarked := by
  refine ⟨fun u => ?_,D.bare_closed w⟩
  let y := D.truePerm.symm (D.bare.perm w z)
  have e : D.truePerm y = D.bare.perm w z := Equiv.apply_symm_apply _ _
  have t : y ∈ D.unmarked := (dead_closed ..).mp (e.symm ▸ u)
  have a : D.bare.perm w y = D.truePerm y := fixed_row D.C₀.wiring t D.w w
  exact (D.bare.perm w).injective (a.trans e) ▸ t

def relative (c : ℝ) (z : I × X) :=
  D.compensator f z - (if z ∈ D.unmarked then 0 else c)

theorem relative_dead (v : D.Active) (c : ℝ) (e : z ∈ D.unmarked) :
    relative D f c z = 0 := by
  rw [relative,ite_eq_left e,sub_zero]
  exact potential_zero (D.bare_grounded v) _ _ (mem_union_right _ e)

theorem relative_delta (c : ℝ) (w : I → Bool) (z : I × X) :
    relative D f c (D.bare.perm w z) - relative D f c z =
    D.compensator f (D.bare.perm w z) - D.compensator f z := by
  simp only [relative,bare_iff,sub_sub_sub_cancel_right]

def branch (b : Bool) (z : I × X) := D.bare.perm (fun _ => b) z

theorem one_bit (z : I × X) (g : I × X → ℝ) :
    (joint D.p).E (fun w => g (D.bare.perm w z)) =
      (D.p z.1).E (fun b => g (branch D b z)) := D.bare_row z g

theorem relative_law (v : D.Active) (c : ℝ) (e : z ∉ D.P) :
    (D.p z.1).E (fun b => D.bias f z (branch D b z) +
      relative D f c (branch D b z) - relative D f c z) = 0 := by
  rw [← one_bit D z (fun y => D.bias f z y + relative D f c y - relative D f c z)]
  by_cases d : z ∈ D.unmarked
  · simp only [Probe.bias,mask,ite_eq_left d,relative_dead D f v c d,
      relative_dead D f v c (D.bare_closed _ d),zero_add,sub_zero,Law.const]
  have r := centered (D.bare_grounded v) (D.bias f) z (not_or.mpr ⟨e,d⟩ ∘ mem_union.mp)
  refine Eq.trans ((joint D.p).congr fun w => ?_) r
  change _ = D.bias f z (D.bare.perm w z) + D.compensator f (D.bare.perm w z) - D.compensator f z
  rw [add_sub_assoc,relative_delta,add_sub_assoc]

omit [Fintype I] [DecidableEq I] [DecidableEq X] [Fintype X] in
theorem coin_stop (e : D.p = Flags.rates p h) {b : Bool} (k : 0 < (D.p i).mass b)
    (z : h i ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => rw [e,Flags.rates,ite_eq_right z,Law.coin_true le_rfl zero_le_one] at k; exact (lt_irrefl _ k).elim

def fires (i : I) (b : Bool) := if i ∈ D.locked then D.w i else b

theorem branch_eq (b : Bool) (i : I) (x : X) :
    branch D b (i,x) = (D.C₀.next i,
      (if fires D i b then Equiv.swap (D.C.edge i).x (D.C.edge i).y else Equiv.refl _) x) := rfl

theorem branch_idle (v : D.Active) (e : D.p = Flags.rates p h)
    (d : ¬(h i = true ∧ (D.C.edge i).Touch x)) (b : Bool) (k : 0 < (D.p i).mass b) :
    branch D b (i,x) = (D.C₀.next i,x) := by
  by_cases t : (D.C.edge i).Touch x
  · have z : h i ≠ true := fun a => d ⟨a,t⟩
    have m : D.w i ≠ true := fun r => z (Flags.status (p := p) (by rw [← e]; exact v : 0 <
        (joint (Flags.rates p h)).mass D.w) r)
    simp [branch_eq,fires,coin_stop D e k z,Bool.eq_false_iff.mpr m]
  exact D.C₀.fixed _ _ _ t

theorem bias_self (i : I) (x : X) :
    D.bias f (i,x) (D.C₀.next i,x) = 0 := by
  simp [Probe.bias,mask,GateCharge.spatial,GateCharge.weight,GateCharge.signed]

theorem relative_idle (v : D.Active) (e : D.p = Flags.rates p h)
    (d : ¬(h i = true ∧ (D.C.edge i).Touch x)) (c : ℝ) (u : (i,x) ∉ D.P) :
    relative D f c (i,x) = relative D f c (D.C₀.next i,x) := by
  have y := relative_law D f v c u
  have k := (D.p i).congr_on (f := fun b => D.bias f (i,x) (branch D b (i,x)) +
    relative D f c (branch D b (i,x)) - relative D f c (i,x))
    (g := fun _ => relative D f c (D.C₀.next i,x) - relative D f c (i,x))
    (fun b l => by rw [branch_idle D v e d b l,bias_self,zero_add])
  rw [Law.const] at k
  exact (sub_eq_zero.mp (k.symm.trans y)).symm

end Gap.Sync

end PD3
