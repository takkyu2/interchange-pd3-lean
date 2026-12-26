module

public import PD3.MeanUpdate

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
def Centered (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ) :=
  ∀ z ∉ P, (joint p).E (fun w => row c g w z) = 0

def freshEnergy (c : Wiring S G) (p : G → Law Bool) (g : S → S → ℝ) :=
  ∑ z, (joint p).E (fun w => row c g w z ^ 2)

def arcPower (c : Wiring S G) (P : Finset S) (g : S → S → ℝ) (w : G → Bool) :=
  if Clear (c.perm w) P then ∑ z ∈ P, tailFlow (c.perm w) P (row c g w) z ^ 2 else 0

def cyclePower (c : Wiring S G) (P : Finset S) (g : S → S → ℝ) (w : G → Bool) :=
  if Single (c.perm w) P then (∑ z ∈ dead (c.perm w) P, row c g w z)^2 else 0

def clearProb (c : Wiring S G) (p : G → Law Bool) (P : Finset S) :=
  (joint p).prob (fun w => Clear (c.perm w) P)

variable {c p} {P : Finset S} {g : S → S → ℝ}

theorem free_mean (h : Centered c p P g) (w : G → Bool) (a : Clear (c.perm w) P) :
    (joint p).E (fun v => free (c.perm w) P (row c g w) (row c g v)) =
    arcPower c P g w - freshEnergy c p g := by
  rw [arcPower,ite_eq_left a,← arc_squares a,freshEnergy,← sum_sub_distrib]
  simp only [free,Law.sum,Law.add,Law.sub,Law.const_mul,Law.const]
  refine sum_congr rfl fun z _ => ?_
  by_cases t : z ∈ P
  · rw [head_pin t]
    ring
  rw [h z t]
  ring

omit [DecidableEq S] in
theorem trapped_mean (h : Centered c p P g) (w : G → Bool) (a : Single (c.perm w) P) :
    (joint p).E (fun v => trapped (c.perm w) P (row c g w) (row c g v)) =
    2*cyclePower c P g w := by
  have e (z) (hz : z ∈ dead (c.perm w) P) :
      row c g w z - (joint p).E (fun v => row c g v z) = row c g w z := by
    rw [h z (fun he => disjoint_left.mp (dead_disjoint _ _) he hz),sub_zero]
  simp only [trapped,cyclePower,a,↓reduceIte,Law.const_mul,Law.sum,Law.sub,Law.const]
  rw [sum_congr rfl e]
  ring

theorem defect_mean (h : Centered c p P g) (w : G → Bool) :
    (joint p).E (fun v => defect (c.perm w) P (row c g w) (row c g v)) =
    arcPower c P g w + 2*cyclePower c P g w -
      ind (Clear (c.perm w) P)*freshEnergy c p g := by
  by_cases a : Clear (c.perm w) P
  · have b : ¬Single (c.perm w) P := fun z => z.1.ne_empty (clear_iff.mp a)
    simp only [clear_defect a,free_mean h w a,cyclePower,ind_true a,b,↓reduceIte]
    ring
  by_cases b : Single (c.perm w) P
  · simp only [defect,a,b,↓reduceIte,zero_add,trapped_mean h w b,arcPower]
    simp
  simp [defect,a,b,arcPower,cyclePower]

/-- Pin-current identity for centered increments. The one-internal-cycle
coefficient is two. The probability is never used as a denominator. -/
theorem centered_identity (h : Conserved c g) (m : Centered c p P g) :
    (joint p).E (arcPower c P g) + 2*(joint p).E (cyclePower c P g) =
    clearProb c p P * freshEnergy c p g := by
  have a := avg_cancel p h P
  simp only [defect_mean m,Law.sub,Law.add,Law.const_mul,Law.mul_const] at a
  exact sub_eq_zero.mp a

theorem centered_le (h : Conserved c g) (m : Centered c p P g) :
    (joint p).E (arcPower c P g) ≤ clearProb c p P * freshEnergy c p g := by
  rw [← centered_identity h m]
  have a : 0 ≤ (joint p).E (cyclePower c P g) := (joint p).nonneg_E
    fun w => by unfold cyclePower; split <;> positivity
  linarith

end Current

end PD3
