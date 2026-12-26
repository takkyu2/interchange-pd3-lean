module

public import PD3.WireIdentity

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
def correct (g : S → S → ℝ) (u : S → ℝ) (z y : S) := g z y + u y - u z

variable {c p} {P : Finset S} {g : S → S → ℝ} {u : S → ℝ}

omit [DecidableEq S] [Fintype G] in
theorem correct_sum (u : S → ℝ) (w : G → Bool) :
    ∑ z, row c (correct g u) w z = ∑ z, row c g w z := by
  simp only [row,correct,sum_sub_distrib,sum_add_distrib,Equiv.sum_comp (c.perm w),
    add_sub_cancel_right]

omit [DecidableEq S] [Fintype G] in
theorem Conserved.corrected (a : Conserved c g) (u : S → ℝ) :
    Conserved c (correct g u) := by
  intro w v
  rw [correct_sum,correct_sum,a w v]

omit [Fintype S] [Fintype G] in
theorem tail_correct (hu : ∀ z ∈ P, u z = 0) (w : G → Bool) {z : S}
    (h : Live (c.perm w) P z) :
    tailFlow (c.perm w) P (row c (correct g u) w) z =
      tailFlow (c.perm w) P (row c g w) z - u z := by
  by_cases e : c.perm w z ∈ P
  · rw [tail_pin e,tail_pin e]
    simp only [row,correct,hu _ e,add_zero]
  rw [tail_next h e,tail_next h e (row c g w),
    tail_correct hu w ((live_forward e).mpr h)]
  unfold row correct
  ring
termination_by lag (c.perm w) P z
decreasing_by rw [lag_succ h e]; omega

omit [Fintype G] in
theorem arc_correct (c : Wiring S G) (g : S → S → ℝ) (hu : ∀ z ∈ P, u z = 0) :
    arcPower c P (correct g u) = arcPower c P g := by
  funext w
  unfold arcPower
  split
  · refine sum_congr rfl fun z hz => ?_
    rw [tail_correct hu w (pin_live _ hz),hu z hz,sub_zero]
  rfl

omit [Fintype G] in
theorem cycle_correct (c : Wiring S G) (P : Finset S) (g : S → S → ℝ) (u : S → ℝ) :
    cyclePower c P (correct g u) = cyclePower c P g := by
  funext w
  simp only [cyclePower,row,correct,sum_sub_distrib,sum_add_distrib,
    (closed_dead (c.perm w) P).sum u,add_sub_cancel_right]

theorem corrected_identity (h : Conserved c g) (a : ∀ z ∈ P, u z = 0)
    (m : Centered c p P (correct g u)) :
    (joint p).E (arcPower c P g) + 2*(joint p).E (cyclePower c P g) =
      clearProb c p P * freshEnergy c p (correct g u) := by
  have e := centered_identity (h.corrected u) m
  rw [cycle_correct,arc_correct c g a] at e
  exact e

end Current

end PD3
