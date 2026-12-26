module

public import PD3.ReadShape
public import Toth34.CycleWord
public import Toth34.SumOsc

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)


omit [Fintype X] in
theorem first_phase (w : I → Bool) {k : ℕ} {x y : X}
    (e : (C.circuit.perm w)^[k] (C.circuit.first,x) = (C.circuit.first,y)) :
    ∃ n : ℕ, k = Fintype.card I * n ∧ (C.spatial w)^[n] x = y := by
  have a := e
  rw [C.follow] at a
  obtain ⟨n,rfl⟩ := C.divides k (Prod.mk.inj a).1
  rw [C.repeat_period] at e
  exact ⟨n,rfl,(Prod.mk.inj e).2⟩

def pins (A : Finset X) (x : X) := face C.circuit.first (insert x A)

def stop (A B : Finset X) (x : X) := pins C A x ∪ face C.circuit.first Bᶜ

def root (x : X) := (C.circuit.first,x)

def tip (A B : Finset X) (x : X) (w : I → Bool) :=
  Current.tip (C.circuit.perm w) (stop C A B x) (root C x)

omit [Fintype X] in
theorem start (A : Finset X) (x : X) : root C x ∈ pins C A x := by simp [pins,root]

theorem stopped (A B : Finset X) (x : X) (w : I → Bool) :
    tip C A B x w ∈ stop C A B x :=
  Current.tip_pin (pin_live _ (mem_union_left _ (start C A x)))

theorem far (A B : Finset X) (x : X) (w : I → Bool)
    (h : tip C A B x w ∉ pins C A x) :
    (tip C A B x w).1 = C.circuit.first ∧ (tip C A B x w).2 ∉ B := by
  have u := (mem_union.mp (stopped C A B x w)).resolve_left h
  obtain ⟨y,hy,e⟩ := mem_image.mp u
  rw [← e]
  exact ⟨rfl,mem_compl.mp hy⟩

abbrev SampleSpace (I X : Type) := Finset X × (I → Bool)

def rateLaw (X : Type) [DecidableEq X] [Fintype X] (p : I → Law Bool) (m : ℝ) :=
  (chooseSet X (m/vol X)).pair (joint p)

def explored (A B : Finset X) (x : X) (w : I → Bool) :=
  Current.readSet (C.circuit.perm w) (pins C A x) (stop C A B x) (root C x)

def obstacles (F B : Finset X) (x : X) (o : SampleSpace I X) :=
  slice C.circuit.first (explored C (F ∪ o.1) B x o.2)

end Gap

end PD3
