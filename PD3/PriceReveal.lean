module

public import PD3.PriceSharp
public import PD3.ScreenWeight

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool
variable {x : Root n s m} {y : Root t s m} {R H B M K : ℕ} {z u v : Vec} {d : Fin 3}
  {a : Tick s m} {i j : Indices 3 n s m}

variable {D : Depth} {A : Setup} {l : List (Indices 3 n s m)} {L : List (Indices 3 t s m)}
  {α : Fin 3} {r b : Bool}

open Harmonic (Vertex around moving)

open CurrentBand Canopy Wind Marks
namespace Price
variable {q e h i : ℕ} {β ε δ : ℝ} {w : ℕ → ℝ}
set_option synthInstance.maxSize 1024

theorem hidden_total {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
    {c : Wiring S G} {g : S → S → ℝ} (Q : G → Law Bool) (P : Finset S)
    (h : Conserved c g) (H : ℝ → ℝ) (u : ∀ z, 0 ≤ H z) :
    (joint Q).E (fun w => H (deadFlow c P g w) * arcSum (c.perm w) P g) ≤
    (joint Q).E (fun w => H (deadFlow c P g w) * refEnergy c Q P g w) := by
  have f := screen_weight Q (empty_subset P) h (H := fun w => H (deadFlow c P g w))
    (fun _ => u _) (fun v w e => congrArg H (reveal_dead (empty_subset P) e g))
  have z (π : Equiv.Perm S) : screen π P ∅ = dead π P := by simp [screen]
  simpa only [otherArcs,sdiff_empty,arcSum,screenEnergy,z,
    refEnergy,remaining] using f

theorem trial_weight (s : ℝ) (d : Fin 3) (P : Finset (Point 3 n)) (m : ℕ)
    (Q : Indices 3 n s m → Law Bool) (H : ℝ → ℝ) (u : ∀ z, 0 ≤ z → 0 ≤ H z) :
    (joint Q).E (fun w => H (trialNet s d P m w) * trialArcs s d P m w) ≤
    (joint Q).E (fun w => H (trialNet s d P m w) * refEnergy (table n s m).circuit.wiring Q
      (face (table n s m).circuit.first P) (chargeAt n s m d) w) := by
  let S := table n s m
  let R := PeriodFlow.pins S P
  let F := chargeAt n s m d
  let c := S.circuit.wiring
  have f : Conserved c F := GateCharge.conserved _ 0 _
  have a (w) : arcSum (c.perm w) R F = trialArcs s d P m w := arc_project S w P F
  have r (w) : deadFlow c R F w ^ 2 = trialNet s d P m w := by
    rw [trialNet,netValue,← dead_sum (table n s m) w]
    rfl
  have t := hidden_total Q R f (fun y => H (y^2)) (fun _ => u _ (sq_nonneg _))
  simp only [a,r] at t
  exact t

def trialZ (o : draw n s m) := trialArcs s 0 o.1 m o.2.2 / V n
def trialH (ρ : ℝ) (o : draw n s m) := ρ * trialNet s 0 o.1 m o.2.2

theorem lot_test (A : Setup) (ρ : ℝ) (H : Finset (Point 3 n) → ℝ → ℝ)
    (u : ∀ P z, 0 ≤ z → 0 ≤ H P z) :
    let μ := lot n s ρ A.p m
    μ.E (fun o => H o.1 (trialNet s 0 o.1 m o.2.2) * trialZ o) ≤
      μ.E (fun o => H o.1 (trialNet s 0 o.1 m o.2.2) * Panel.refDensity A 0 o) := by
  intro μ
  simp only [μ,experiment,Law.pair_E,flags_E]
  refine Law.mono _ fun P => Law.mono _ fun h => ?_
  simp only [trialZ,Panel.refDensity,div_eq_mul_inv,← mul_assoc,Law.mul_const]
  exact mul_le_mul_of_nonneg_right (trial_weight s 0 P m (Flags.rates A.p h) (H P) (u P))
    (inv_nonneg.mpr (V_pos n).le)

theorem lot_capped (A : Setup) {D : ℝ} (p : 0 ≤ ρ) (d : 0 ≤ D) :
    let μ := lot n s ρ A.p m
    μ.E (fun o => min (trialH ρ o) D * trialZ o) ≤
      μ.E (fun o => min (trialH ρ o) D * Panel.refDensity A 0 o) :=
  lot_test A ρ (fun _ y => min (ρ*y) D) (fun _ _ h => le_min (mul_nonneg p h) d)

end Price
end Gap.Sync

end PD3
