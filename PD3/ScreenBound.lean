module

public import PD3.ScreenFiber

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {π τ : Equiv.Perm S} {P U A : Finset S} {x y : S}
  {c : Wiring S G} {p : G → Law Bool} {w v : G → Bool} {g : S → S → ℝ}

theorem Fiber.square {I : Type*} {F : (G → Bool) → I} {B : Finset G}
    (a : Fiber c F w B U) (h : 0 < (joint p).mass w) (q : Conserved (freeze c B w) g) :
    (joint p).cond F w (fun v => arcSum (c.perm v) U g) ≤ energy (freeze c B w) p U g := by
  rw [a.conditional h (fun π => arcSum π U g)]
  refine le_trans ?_ (conditional_bound (a.grounded h) q)
  apply div_le_div_of_nonneg_right _ (a.grounded h).prob_pos.le
  refine le_of_eq ((joint p).congr fun v => ?_)
  by_cases e : Clear ((freeze c B w).perm v) U
  · rw [arcPower,ite_eq_left e,ind_true e,one_mul]
    rfl
  rw [arcPower,ite_eq_right e,ind_false e,zero_mul]

def screenEnergy (c : Wiring S G) (p : G → Law Bool) (P A : Finset S)
    (g : S → S → ℝ) (w : G → Bool) :=
  let U := screen (c.perm w) P A
  energy (freeze c (exposed c U) w) p (P ∪ U) (mask U g)

/-- The remaining arcs are still cut at the original pins after disclosure.
No destinations or lengths of the remaining arcs are conditioned on. -/
theorem screen_bound (d : A ⊆ P) (h : 0 < (joint p).mass w) (q : Conserved c g) :
    (joint p).cond (reveal c P A) w (fun v => otherArcs (c.perm v) P A g) ≤
      screenEnergy c p P A g w := by
  refine le_trans ?_ ((screen_fiber c d w).square h (q.masked _ _))
  refine le_of_eq ((joint p).cond_congr _ _ fun v e => ?_)
  have r := congrArg (fun u => u.2.1) e
  change screen (c.perm v) P A = screen (c.perm w) P A at r
  rw [← r,screen_cost _ d]

end Current

end PD3
