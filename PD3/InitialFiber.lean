module

public import PD3.InitialRead

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (C : Schedule I X) (p : I → Law Bool)
  {x : X} {t : ℕ} {U A B : Finset X} {w v : I → Bool}

def takeCell (x : X) (t : ℕ) (U A B : Finset X) (w : I → Bool) :=
  B = region C x t U w ∧ x ∉ A ∧ tip C A B x w ∉ pins C A x

def sameCell (x : X) (A B : Finset X) (v w : I → Bool) :=
  Current.observeArc C.circuit.wiring (pins C A x) (stop C A B x) (root C x) v =
    Current.observeArc C.circuit.wiring (pins C A x) (stop C A B x) (root C x) w

theorem initial_const (e : sameCell C x A B v w) (g : takeCell C x t U A B w) :
    (∀ j ≤ t, (C.spatial v)^[j] x = (C.spatial w)^[j] x) ∧ takeCell C x t U A B v := by
  have a : root C x ∈ stop C A B x := mem_union_left _ (start C A x)
  have u := reach_prefix C g.1 g.2.2
  have b (j : ℕ) (l : j ≤ t) : (C.spatial v)^[j] x = (C.spatial w)^[j] x := by
    have y := seen_initial C (insert x A) a e ((Nat.mul_le_mul_left _ l).trans u)
    rw [root,C.repeat_period,C.repeat_period] at y
    exact (Prod.mk.inj y).2
  have d : tip C A B x v = tip C A B x w := Current.seen_tip e a
  exact ⟨b,g.1.trans (region_eq C U b).symm,g.2.1,d.symm ▸ g.2.2⟩

theorem weighted_cell {F : (I → Bool) → ℝ} (h : Initial C x t F)
    (U A B : Finset X) :
    (joint p).E (fun w => F w * ind (takeCell C x t U A B w) *
      ind (Route.exit (C.circuit.perm w) (pins C A x) (root C x) = some (root C x))) =
      (joint p).E (fun w => F w * ind (takeCell C x t U A B w) *
        Current.resumeProb C.circuit.wiring p (pins C A x) (stop C A B x)
          (root C x) (root C x) w) := by
  apply Current.resume_payoff C.circuit.wiring p (show pins C A x ⊆ stop C A B x from subset_union_left) (start C A x) (root C x)
    (fun w => F w * ind (takeCell C x t U A B w))
  · intro v w e
    by_cases a : takeCell C x t U A B w
    · obtain ⟨d,b⟩ := initial_const C e a
      rw [ind_true a,ind_true b,h v w d]
    have k : ¬ takeCell C x t U A B v := fun g => a (initial_const C e.symm g).2
    rw [ind_false a,ind_false k,mul_zero,mul_zero]

end Gap

end PD3
