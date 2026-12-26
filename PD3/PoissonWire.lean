module

public import PD3.PositiveCell

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)
def drift (c : Wiring S G) (p : G → Law Bool) (g : S → S → ℝ) (z : S) :=
  (joint p).E (fun w => row c g w z)

def green (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (a : S → ℝ) :=
  invFun (operator c p P) (fun z => if z ∈ P then 0 else a z)

def potential (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ) :=
  green c p P (drift c p g)

def energy (c : Wiring S G) (p : G → Law Bool) (P : Finset S) (g : S → S → ℝ) :=
  freshEnergy c p (correct g (potential c p P g))

variable {c p} {P : Finset S} {g : S → S → ℝ}

theorem green_eq (h : Grounded c p P) (a : S → ℝ) :
    operator c p P (green c p P a) = fun z => if z ∈ P then 0 else a z :=
  rightInverse_invFun (LinearMap.injective_iff_surjective.mp h.injective) _

theorem green_zero (h : Grounded c p P) (a : S → ℝ) {z} (e : z ∈ P) :
    green c p P a z = 0 := by
  simpa [operator,e] using congrFun (green_eq h a) z

theorem green_interior (h : Grounded c p P) (a : S → ℝ) {z} (e : z ∉ P) :
    green c p P a z - transition c p (green c p P a) z = a z := by
  simpa [operator,e] using congrFun (green_eq h a) z

theorem centered (h : Grounded c p P) (g : S → S → ℝ) :
    Centered c p P (correct g (potential c p P g)) := by
  intro z hz
  have a := green_interior h (drift c p g) hz
  unfold potential
  simp only [row,correct,Law.sub,Law.add,Law.const]
  unfold transition at a
  unfold drift row at a ⊢
  linarith

theorem potential_zero (h : Grounded c p P) (g : S → S → ℝ) :
    ∀ z ∈ P, potential c p P g z = 0 :=
  fun _ hz => green_zero h _ hz

/-- The current identity in a two-port product experiment. Energy here is
the sum of one-step mean squares after the unique Dirichlet correction. -/
theorem identity (h : Grounded c p P) (e : Conserved c g) :
    (joint p).E (arcPower c P g) + 2*(joint p).E (cyclePower c P g) =
      clearProb c p P * energy c p P g :=
  corrected_identity e (potential_zero h g) (centered h g)

theorem arc_bound (h : Grounded c p P) (e : Conserved c g) :
    (joint p).E (arcPower c P g) ≤ clearProb c p P * energy c p P g := by
  rw [← identity h e]
  have a : 0 ≤ (joint p).E (cyclePower c P g) := (joint p).nonneg_E
    fun w => by unfold cyclePower; split <;> positivity
  linarith

theorem conditional_bound (h : Grounded c p P) (e : Conserved c g) :
    (joint p).E (arcPower c P g) / clearProb c p P ≤ energy c p P g := by
  rw [div_le_iff₀ h.prob_pos,mul_comm]
  exact arc_bound h e

end Current

end PD3
