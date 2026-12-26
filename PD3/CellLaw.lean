module

public import PD3.ExitEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  (c : Wiring S G) (p : G → Law Bool)

/-- An observation which fixes coordinates and imposes just the absence
of unmarked cycles on a specified set of pins. This predicate uses the
actual fiber of F, so extra conditioning on future events is excluded. -/
def Fiber {I : Type*} (c : Wiring S G) (F : (G → Bool) → I)
    (w : G → Bool) (A : Finset G) (P : Finset S) : Prop :=
  ∀ v, F v = F w ↔ (∀ i ∈ A, v i = w i) ∧ Clear (c.perm v) P

variable {I : Type*} {F : (G → Bool) → I} {A : Finset G} {P : Finset S}
  {c p} {w : G → Bool}

omit [DecidableEq S] [Fintype S] [Fintype G] in
theorem Fiber.clear (h : Fiber c F w A P) : Clear (c.perm w) P :=
  ((h w).mp rfl).2

omit [DecidableEq S] [Fintype S] [Fintype G] in
theorem blend_of_agree {v : G → Bool} (h : ∀ i ∈ A, v i = w i) (r : G → Bool) :
    blend A v r = blend A w r := by
  funext i
  by_cases e : i ∈ A
  · simp [blend,e,h i e]
  simp [blend,e]

omit [DecidableEq S] [Fintype S] [Fintype G] in
theorem blend_refl (A : Finset G) (w : G → Bool) : blend A w w = w := by
  ext i
  simp [blend]

omit [DecidableEq S] in
theorem Fiber.grounded (h : Fiber c F w A P) (b : 0 < (joint p).mass w) :
    Grounded (freeze c A w) p P := by
  apply Grounded.of_clear b
  simpa [freeze,blend_refl] using h.clear

omit [DecidableEq S] [Fintype S] in
theorem Fiber.factor (h : Fiber c F w A P) (p : G → Law Bool) (g : Equiv.Perm S → ℝ) :
    (joint p).E (fun v => ind (F v = F w) * g (c.perm v)) =
    (joint p).prob (fun v => ∀ i ∈ A, v i = w i) * marked (freeze c A w) p P g := by
  rw [← blend_mean p A,Law.prob,← Law.mul_const]
  apply (joint p).congr
  intro v
  have a (r : G → Bool) : (∀ i ∈ A, blend A v r i = w i) ↔ ∀ i ∈ A, v i = w i := by
    constructor <;> intro t i hi <;> simpa [blend,hi] using t i hi
  by_cases e : ∀ i ∈ A, v i = w i
  · simp only [h _,a,eq_true e,true_and,ind_true,one_mul]
    simp only [blend_of_agree e]
    rfl
  simp [h _,a,e]

omit [DecidableEq S] [Fintype S] in
theorem Fiber.mass (h : Fiber c F w A P) (p : G → Law Bool) :
    (joint p).prob (fun v => F v = F w) =
    (joint p).prob (fun v => ∀ i ∈ A, v i = w i) * clearProb (freeze c A w) p P := by
  simpa [Law.prob,clearProb,marked] using h.factor p (fun _ => 1)

omit [DecidableEq S] [Fintype S] in
theorem Fiber.conditional (h : Fiber c F w A P) (b : 0 < (joint p).mass w)
    (g : Equiv.Perm S → ℝ) :
    (joint p).cond F w (fun v => g (c.perm v)) =
    marked (freeze c A w) p P g / clearProb (freeze c A w) p P := by
  have a := (joint p).cell_pos F b
  rw [h.mass] at a
  rw [Law.cond,h.factor p g,h.mass,mul_div_mul_left _ _
    (left_ne_zero_of_mul a.ne')]

omit [Fintype S] in
theorem Fiber.arrival (h : Fiber c F w A P) (b : 0 < (joint p).mass w)
    (y z : S) :
    (joint p).cond F w (fun v => ind (Route.arrival (c.perm v) P z = some y)) =
      hit (freeze c A w) p P y z :=
  h.conditional b (fun π => ind (Route.arrival π P z = some y))

theorem Fiber.exit (h : Fiber c F w A P) (b : 0 < (joint p).mass w)
    (y z : S) :
    (joint p).cond F w (fun v => ind (Route.exit (c.perm v) P z = some y)) =
      transition (freeze c A w) p (hit (freeze c A w) p P y) z :=
  (h.conditional b (fun π => ind (Route.exit π P z = some y))).trans
    (exit_colour _ _ _ (fun v => ind (v = some y)) _)

end Current

end PD3
