module

public import PD3.DualCost
public import Toth34.Circuit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}

namespace GateCharge
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Circuit I X) (p : I → Law Bool)

def signed (e : Bond X) (a : ℝ) (x : X) : ℝ :=
  if x = e.x then a else if x = e.y then -a else 0

def weight (r a : I → ℝ) (z y : I × X) :=
  signed (C.edge z.1) (if z.2 = y.2 then r z.1 else a z.1) z.2

def spatial (a : I → ℝ) := weight C 0 a

omit [DecidableEq I] [Fintype X] in
theorem signed_mate (a : ℝ) (i : I) : signed (C.edge i) a (C.edge i).y = -a := by
  simp [signed,(C.edge i).ne.symm]

omit [Fintype X] in
theorem slot (F : I × X → I × X → ℝ) (i : I) (x : X) :
    (joint p).E (fun w => F (i,x) (C.perm w (i,x))) =
      (p i).mass true * F (i,x) (C.next i,Equiv.swap (C.edge i).x (C.edge i).y x) +
      (p i).mass false * F (i,x) (C.next i,x) := by
  have e := joint_eval p i (fun b => F (i,x) (C.next i,
    (if b then Equiv.swap (C.edge i).x (C.edge i).y else Equiv.refl X) x))
  simpa [Circuit.action,Law.E,Fintype.sum_bool] using e

omit [DecidableEq I] in
theorem pair_sum {i : I} (F : X → ℝ) (h : ∀ z, ¬(C.edge i).Touch z → F z = 0) :
    (∑ z, F z) = F (C.edge i).x + F (C.edge i).y := by
  have b := flip_sum (C.edge i).ne (f := F)
    (fun z u v => h z (not_or.mpr ⟨u,v⟩)) univ
  simpa only [mem_univ,↓reduceIte] using b

theorem local_sum (F : I × X → I × X → ℝ) (i : I)
    (h : ∀ z, ¬(C.edge i).Touch z → F (i,z) (C.next i,z) = 0) :
    (∑ x, (joint p).E fun w => F (i,x) (C.wiring.perm w (i,x))) =
      (p i).mass true * (F (i,(C.edge i).x) (C.next i,(C.edge i).y) +
        F (i,(C.edge i).y) (C.next i,(C.edge i).x)) +
      (p i).mass false * (F (i,(C.edge i).x) (C.next i,(C.edge i).x) +
        F (i,(C.edge i).y) (C.next i,(C.edge i).y)) := by
  change (∑ x, (joint p).E fun w => F (i,x) (C.perm w (i,x))) = _
  rw [pair_sum C (i := i) _ (fun z u => by simp only [C.fixed _ _ _ u,h z u,Law.const])]
  rw [slot,slot,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

theorem total_zero (r a : I → ℝ) (w : I → Bool) :
    ∑ z, row C.wiring (weight C r a) w z = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  rw [pair_sum C (i := i) _ (fun z h => by
    simp [row,weight,signed,(not_or.mp h).1,(not_or.mp h).2])]
  cases t : w i <;> simp [row,weight,Circuit.wiring,Circuit.action,t,signed,
    (C.edge i).ne,(C.edge i).ne.symm]

theorem conserved (r a : I → ℝ) : Conserved C.wiring (weight C r a) :=
  fun v w => (total_zero C r a v).trans (total_zero C r a w).symm


def split (a : I → ℝ) :=
  weight C (fun i => (p i).mass true * (a i / 2) / (p i).mass false) (fun i => a i / 2)

theorem transfer (h : ∀ i, 0 < (p i).mass false) (a : I → ℝ) (P : Finset (I × X)) :
    Represents C.wiring p P (spatial C a) (split C p a) := by
  intro u _
  simp only [drift,← Law.const_mul]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have z : ∀ x, ¬(C.edge i).Touch x →
      split C p a (i,x) (C.next i,x) * (u (i,x) - u (C.next i,x)) = 0 := by
    intro x d
    simp [split,weight,signed,(not_or.mp d).1,(not_or.mp d).2]
  have t : ∀ x, ¬(C.edge i).Touch x →
      u (i,x) * spatial C a (i,x) (C.next i,x) = 0 := by
    intro x d
    simp [spatial,weight,signed,(not_or.mp d).1,(not_or.mp d).2]
  refine (local_sum C p (fun z y => split C p a z y * (u z - u y)) i z).trans ?_
  refine Eq.trans ?_ (local_sum C p (fun z y => u z * spatial C a z y) i t).symm
  simp [split,spatial,weight,signed,(C.edge i).ne,(C.edge i).ne.symm]
  have m := h i
  field_simp
  ring

theorem weight_square (r a : I → ℝ) :
    freshEnergy C.wiring p (weight C r a) =
      ∑ i, ((p i).mass true * (2 * (a i)^2) + (p i).mass false * (2 * (r i)^2)) := by
  rw [freshEnergy,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have z : ∀ x, ¬(C.edge i).Touch x → weight C r a (i,x) (C.next i,x) ^ 2 = 0 := by
    intro x d
    simp [weight,signed,(not_or.mp d).1,(not_or.mp d).2]
  refine (local_sum C p (fun z y => weight C r a z y ^ 2) i z).trans ?_
  simp [weight,signed,(C.edge i).ne,(C.edge i).ne.symm]
  ring

omit [DecidableEq I] [Fintype X] in
theorem weight_sub (r a t b : I → ℝ) :
    (fun z y => weight C r a z y - weight C t b z y) =
      weight C (r - t) (a - b) := by
  funext z y
  simp only [weight,signed,Pi.sub_apply]
  split_ifs <;> ring

theorem free_energy {P : Finset (I × X)} (d : Grounded C.wiring p P)
    (h : ∀ i, 0 < (p i).mass false) (a : I → ℝ) :
    energy C.wiring p P (spatial C a) ≤
      ∑ i, 2 * ((p i).mass true / (p i).mass false) * (a i)^2 := by
  refine (flow_energy d (transfer C p h a P)).trans_eq ?_
  unfold spatial split
  rw [weight_sub,weight_square,weight_square,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,Pi.zero_apply]
  have m := h i
  have v := (p i).bool_norm
  rw [show (p i).mass true = 1 - (p i).mass false by linarith]
  field_simp
  ring



/-- A non-asymptotic inequality on the original product of switches.
The single unpinned cycle contributes twice. -/
theorem pin_bound {P : Finset (I × X)} (d : Grounded C.wiring p P)
    (h : ∀ i, 0 < (p i).mass false) (a : I → ℝ) :
    (joint p).E (arcPower C.wiring P (spatial C a)) +
      2 * (joint p).E (cyclePower C.wiring P (spatial C a)) ≤
    clearProb C.wiring p P * ∑ i, 2 * ((p i).mass true / (p i).mass false) * (a i)^2 := by
  rw [identity d (show Conserved C.wiring (spatial C a) from conserved C 0 a)]
  exact mul_le_mul_of_nonneg_left (free_energy C p d h a) d.prob_pos.le


end GateCharge


end Current

end PD3
