module

public import PD3.Toggle
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Splice Two
namespace TraceArc
variable {X : Type} [Fintype X] [DecidableEq X]
  {π τ : Equiv.Perm X} {f : X → X → ℝ} {x y : X} {i j t k r h : ℕ}

def sumTo (π : Equiv.Perm X) (f : X → X → ℝ) :=
  paid π (fun x => f x (π x))

def Big (π : Equiv.Perm X) (f : X → X → ℝ) (a : ℝ) :=
  ∃ (x : X) (t : ℕ), Long π x (t-1) ∧ a < |sumTo π f x t|

def LargeCycle (π : Equiv.Perm X) (f : X → X → ℝ) (a : ℝ) :=
  ∃ (x : X) (t : ℕ), Long π x (t-1) ∧ π^[t] x = x ∧ a < |sumTo π f x t|

def row (π : Equiv.Perm X) (f : X → X → ℝ) (x y : X) :=
  reward π {x,y} (fun a => f a (π a)) x

def Source (f : X → X → ℝ) (x y : X) (r h : ℕ) (π : Equiv.Perm X) :=
  Ready π (2*r) x y ∧ Same π x y ∧ 5*(h:ℝ) < |row π f x y|

def Sink (f : X → X → ℝ) (x y : X) (r h : ℕ) (π : Equiv.Perm X) :=
  Ready π r x y ∧ ¬Same π x y ∧ LargeCycle π f (3*(h:ℝ))

omit [Fintype X] [DecidableEq X] in
theorem pay_le (p : ∀ x y, |f x y| ≤ 1) (π : Equiv.Perm X) (x : X) (i : ℕ) :
    |sumTo π f x i| ≤ (i:ℝ) := by
  unfold sumTo paid
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := range i) (fun j _ => p (π^[j] x) (π (π^[j] x)))

theorem cuts_cost (p : ∀ x y, |f x y| ≤ 1)
    (c : Cut π τ {x,y} x y i j) (e : i < r) (b : j < r) :
    |row τ f y x - row π f x y| ≤ 2*(r:ℝ) := by
  have a := c.comm.difference (f := fun z => f z (τ z)) (g := fun z => f z (π z))
    (fun z u v => congrArg (f z) (c.flip.rest z v u))
  unfold row
  rw [show ({y,x} : Finset X) = {x,y} from pair_comm ..,a]
  refine (abs_sub ..).trans ?_
  have l : ((i+1:ℕ):ℝ) ≤ r := by exact_mod_cast e
  have m : ((j+1:ℕ):ℝ) ≤ r := by exact_mod_cast b
  rw [two_mul]
  exact add_le_add ((pay_le p τ y _).trans m) ((pay_le p π x _).trans l)

theorem closed_at (d : x ≠ y) (a : ¬Same π x y) {b : ℝ}
    (g : b < |row π f y x|) :
    LargeCycle π f b := by
  have hy : y ∈ ({x,y} : Finset X) := by simp
  have hx : x ∈ ({x,y} : Finset X) := by simp
  have t : Current.tip π {x,y} x = x :=
    (mem_insert.mp (Current.tip_pin (pin_live π hx))).resolve_right
      fun h => a ((next_iff d).mpr (mem_singleton.mp h))
  have q : Current.tip π {x,y} y = y := mem_singleton.mp
    ((mem_insert.mp (Current.tip_pin (pin_live π hy))).resolve_left
      fun e => d (Current.tip_inj hx hy (t.trans e.symm)))
  rw [row,show ({y,x} : Finset X) = {x,y} from pair_comm ..] at g
  exact ⟨y,lag π {x,y} y + 1,initial_long hy,q,g⟩

theorem sent (p : ∀ x y, |f x y| ≤ 1) (q : r ≤ h) (a : Source f x y r h π)
    (e : i < r) (b : j < r) (u : Flip π τ (π^[i] x) (π^[j] y)) :
    Sink f x y r h τ := by
  obtain ⟨c,_,v⟩ := eligible a.1 e b u
  have d : ¬Same τ x y := fun z => (toggles c).mp z a.2.1
  refine ⟨v,d,closed_at c.ne d ?_⟩
  have l := abs_sub_abs_le_abs_sub (row π f x y) (row τ f y x)
  rw [abs_sub_comm (row π f x y)] at l
  linarith only [l,cuts_cost p c e b,Nat.cast_le (α := ℝ) |>.mpr q,a.2.2]

omit [Fintype X] [DecidableEq X] in
theorem simple_ne (q : Long π x (t-1)) (e : i < j) (b : j < t) :
    π^[i] x ≠ π^[j] x := by
  have a : i ≤ j := e.le
  intro w
  have l : π^[j-i] x = x := π.injective.iterate i (by
    rw [← iterate_add_apply,Nat.add_sub_of_le a,w])
  exact q (j-i-1) (by omega) (by rw [show j-i-1+1 = j-i by omega,l])

omit [DecidableEq X] [Fintype X] in
theorem pay_add (π : Equiv.Perm X) (f : X → X → ℝ) (x : X) (i j : ℕ) :
    sumTo π f x (i+j) = sumTo π f x i + sumTo π f (π^[i] x) j := by
  unfold sumTo paid
  rw [sum_range_add]
  congr 1
  exact sum_congr rfl fun k _ => by rw [add_comm i k,iterate_add_apply]

theorem separated (q : Long π x (t-1)) (d : i+2*r < j) (b : j+2*r < t) :
    Ready π (2*r) (π^[i] x) (π^[j] x) ∧
    lag π {π^[i] x,π^[j] x} (π^[i] x)+1 = j-i := by
  let z := π^[i] x
  let w := π^[j] x
  let P : Finset X := {z,w}
  have l : z ∈ P := by simp [P]
  have v : w ∈ P := by simp [P]
  have f : j-i-1 ≤ lag π P z := by
    rw [no_pin l]
    intro a h
    change π^[a+1] (π^[i] x) ∉ ({π^[i] x,π^[j] x} : Finset X)
    rw [← iterate_add_apply,mem_insert,mem_singleton]
    exact not_or.mpr ⟨(simple_ne q (by omega) (by omega)).symm,simple_ne q (by omega) (by omega)⟩
  have g : lag π P z ≤ j-i-1 := by
    apply lag_le
    rw [← iterate_succ_apply]
    change π^[j-i-1+1] (π^[i] x) ∈ P
    rw [← iterate_add_apply,show j-i-1+1+i = j by omega]
    exact v
  have u : 2*r ≤ lag π P w := by
    rw [no_pin v]
    intro a h
    change π^[a+1] (π^[j] x) ∉ ({π^[i] x,π^[j] x} : Finset X)
    rw [← iterate_add_apply,mem_insert,mem_singleton]
    exact not_or.mpr ⟨(simple_ne q (by omega) (by omega)).symm,
      (simple_ne q (by omega) (by omega)).symm⟩
  change Ready π (2*r) z w ∧ lag π P z+1 = j-i
  exact ⟨(ready_iff ..).mpr ⟨simple_ne q (by omega) (by omega),
    (show 2*r ≤ j-i-1 by omega).trans f,u⟩,by omega⟩

end TraceArc

end PD3
