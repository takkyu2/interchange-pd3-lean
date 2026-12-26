module

public import PD3.ChargeEnergy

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

def off (A : Finset I) (a : I → ℝ) (i : I) := if i ∈ A then 0 else a i

variable {A : Finset I} {a : I → ℝ} {v : I → Bool}
  {f F : I × X → I × X → ℝ}

omit [Fintype X] in
theorem leave (v w : I → Bool) (z : I × X)
    (h : ∀ z y : I × X, z.1 ∈ A → f z y = 0) :
    row (freeze C.wiring A v) f w z = row C.wiring f w z := by
  obtain ⟨i,x⟩ := z
  by_cases e : i ∈ A
  · exact (h _ _ e).trans (h _ _ e).symm
  simp [row,freeze,Circuit.wiring,Circuit.action,blend,e]

theorem leave_square (v : I → Bool) (h : ∀ z y : I × X, z.1 ∈ A → f z y = 0) :
    freshEnergy (freeze C.wiring A v) p f = freshEnergy C.wiring p f := by
  simp only [freshEnergy,leave C _ _ _ h]

theorem leave_div {P : Finset (I × X)} (v : I → Bool)
    (h : ∀ z y : I × X, z.1 ∈ A → f z y = 0) (k : ∀ z y : I × X, z.1 ∈ A → F z y = 0)
    (d : Represents C.wiring p P f F) :
    Represents (freeze C.wiring A v) p P f F := by
  intro u b
  have e (z : I × X) (w : I → Bool) :
      row (freeze C.wiring A v) F w z * (u z - u ((freeze C.wiring A v).perm w z)) =
      row C.wiring F w z * (u z - u (C.wiring.perm w z)) :=
    leave C v w z (f := fun z y => F z y * (u z - u y)) (fun z y h => by rw [k z y h,zero_mul])
  simp only [e,drift,leave C _ _ _ h]
  exact d u b

theorem leave_energy {P : Finset (I × X)}
    (d : Grounded (freeze C.wiring A v) p P)
    (h : ∀ i, 0 < (p i).mass false) (a : I → ℝ) :
    energy (freeze C.wiring A v) p P (spatial C (off A a)) ≤
      ∑ i, 2 * ((p i).mass true / (p i).mass false) * (off A a i)^2 := by
  have b : ∀ z y : I × X, z.1 ∈ A → spatial C (off A a) z y = 0 := by
    intro z y e
    simp [spatial,weight,signed,off,e]
  have k : ∀ z y : I × X, z.1 ∈ A → split C p (off A a) z y = 0 := by
    intro z y e
    simp [split,weight,signed,off,e]
  refine (flow_energy d (leave_div C p v b k (transfer C p h _ P))).trans_eq ?_
  rw [leave_square C p v (A := A) (fun z y u => by rw [b z y u,k z y u,sub_self]),
    leave_square C p v k]
  unfold spatial split
  rw [weight_sub,weight_square,weight_square,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,Pi.zero_apply]
  have m := h i
  have t := (p i).bool_norm
  rw [show (p i).mass true = 1 - (p i).mass false by linarith]
  field_simp
  ring

end GateCharge


end Current

end PD3
