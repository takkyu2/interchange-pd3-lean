module

public import PD3.ScreenWeight

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {π τ : Equiv.Perm S} {P U A : Finset S} {x y : S}
  {c : Wiring S G} {p : G → Law Bool} {w v : G → Bool} {g : S → S → ℝ}

def arcCross (c : Wiring S G) (P : Finset S) (f g : S → S → ℝ) (w : G → Bool) :=
  ∑ x ∈ P, arcFlow c P f w x ^ 2 * otherArcs (c.perm w) P {x} g

def arcSingle (c : Wiring S G) (P : Finset S) (f g : S → S → ℝ) (w : G → Bool) :=
  ∑ x ∈ P, arcFlow c P f w x ^ 2 * arcFlow c P g w x ^ 2

def screenMean (c : Wiring S G) (p : G → Law Bool) (P A : Finset S)
    (g : S → S → ℝ) (w : G → Bool) :=
  (joint p).cond (reveal c P A) w (fun v => otherArcs (c.perm v) P A g)

omit [Fintype S] [Fintype G] in
theorem arc_split (c : Wiring S G) (P : Finset S) (f g : S → S → ℝ) (w : G → Bool) :
    arcSum (c.perm w) P f * arcSum (c.perm w) P g =
      arcCross c P f g w + arcSingle c P f g w := by
  unfold arcSum arcCross arcSingle otherArcs
  rw [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun x h => ?_
  rw [← mul_add,sdiff_singleton_eq_erase]
  exact congrArg (arcFlow c P f w x ^ 2 * ·) (sum_erase_add _
    (fun z => arcFlow c P g w z ^ 2) h).symm

theorem arc_cross_read (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (f g : S → S → ℝ) :
    (joint p).E (arcCross c P f g) =
    (joint p).E (fun w => ∑ x ∈ P,
      arcFlow c P f w x ^ 2 * screenMean c p P {x} g w) := by
  unfold arcCross
  rw [Law.sum,Law.sum]
  refine sum_congr rfl fun x hx => screened_total p ?_
  intro v w e
  exact congrArg (· ^ 2) (reveal_flow (singleton_subset_iff.mpr hx) e f (mem_singleton_self x))

theorem arc_cross_energy (p : G → Law Bool) (P : Finset S) (f : S → S → ℝ) (q : Conserved c g) :
    (joint p).E (arcCross c P f g) ≤
    (joint p).E (fun w => ∑ x ∈ P,
      arcFlow c P f w x ^ 2 * screenEnergy c p P {x} g w) := by
  rw [arc_cross_read]
  exact (joint p).mono_on fun _ h => sum_le_sum fun _ hx => mul_le_mul_of_nonneg_left
    (screen_bound (singleton_subset_iff.mpr hx) h q) (sq_nonneg _)

end Current

end PD3
