module

public import PD3.BlendControl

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
namespace Panel
variable {Ω : Type} [Fintype Ω] {P : Panel Ω s m} {ω : Ω} {k : Key s m}

open Canopy
section
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
variable (U : Probe I X) (f g : I → ℝ)

omit [Fintype X] [DecidableEq I] in
theorem spatial_add (C : Circuit I X) (z y : I × X) :
    GateCharge.spatial C (f+g) z y =
      GateCharge.spatial C f z y + GateCharge.spatial C g z y := by
  simp only [GateCharge.spatial,GateCharge.weight,GateCharge.signed,Pi.add_apply,Pi.zero_apply]
  split_ifs <;> ring

theorem bias_add (z y : I × X) :
    U.bias (f+g) z y = U.bias f z y + U.bias g z y := by
  simp only [Probe.bias,mask,spatial_add]
  split <;> simp

theorem adjust_add (a : U.Active) :
    U.compensator (f+g) = U.compensator f + U.compensator g := by
  have p := U.bare_grounded a
  apply p.injective
  rw [map_add]
  simp only [Probe.compensator,potential,green_eq p]
  ext z
  simp only [Pi.add_apply,drift,Current.row,bias_add,Law.add]
  split <;> simp

theorem received_add (a : U.Active) :
    destination U (f+g) (U.compensator (f+g)) =
    destination U f (U.compensator f) + destination U g (U.compensator g) +
    destination U f (U.compensator g) + destination U g (U.compensator f) := by
  rw [adjust_add U f g a]
  simp only [destination,← sum_add_distrib,← Law.add]
  refine sum_congr rfl fun z _ => Law.congr _ fun w => ?_
  simp only [Current.row,bias_add,Pi.add_apply]
  ring

theorem fresh_add (e : ∀ i, f i = 0 ∨ g i = 0) :
    freshEnergy U.bare U.p (U.bias (f+g)) =
    freshEnergy U.bare U.p (U.bias f) + freshEnergy U.bare U.p (U.bias g) := by
  simp only [freshEnergy,← sum_add_distrib,← Law.add]
  refine sum_congr rfl fun z _ => Law.congr _ fun w => ?_
  rw [Current.row,bias_add,Current.row,Current.row]
  rcases e z.1 with b|b <;>
    simp [Probe.bias,mask,GateCharge.spatial,GateCharge.weight,GateCharge.signed,b]

theorem ref_add_le (a : U.Active) :
    refEnergy U.C₀.wiring U.p U.P (GateCharge.spatial U.C₀ (f+g)) U.w ≤
    2 * (refEnergy U.C₀.wiring U.p U.P (GateCharge.spatial U.C₀ f) U.w +
      refEnergy U.C₀.wiring U.p U.P (GateCharge.spatial U.C₀ g) U.w) := by
  let E (h : I → ℝ) := freshEnergy U.bare U.p (correct (U.bias h) (U.compensator h))
  change E (f+g) ≤ 2 * (E f + E g)
  simp only [E,freshEnergy,← sum_add_distrib,← Law.add,mul_sum,← Law.const_mul]
  refine sum_le_sum fun z _ => Law.mono _ fun w => ?_
  simp only [Current.row,correct,bias_add,adjust_add U f g a,Pi.add_apply]
  generalize U.bare.perm w z = y
  linarith only [sq_nonneg (U.bias f z y + U.compensator f y - U.compensator f z -
    (U.bias g z y + U.compensator g y - U.compensator g z))]

theorem expanded (a : U.Active) (e : ∀ i, f i = 0 ∨ g i = 0) :
    let T := fun b k : I → ℝ =>
      freshEnergy U.bare U.p (U.bias b) + 2*destination U b (U.compensator k)
    refEnergy U.C₀.wiring U.p U.P (GateCharge.spatial U.C₀ (f+g)) U.w =
      T f f + T g g + T f g + T g f -
      freshEnergy U.bare U.p (U.bias f) - freshEnergy U.bare U.p (U.bias g) := by
  dsimp only
  rw [corrector_identity _ a,received_add U f g a,fresh_add U f g e]
  ring

end

def slant {n m : ℕ} {s : ℝ} : Indices 3 n s m → ℝ := direction 0 + direction 1

theorem separate (i : Indices 3 n s m) : direction 0 i = 0 ∨ direction 1 i = 0 := by
  by_cases b : i.2.1.val.2 = 0
  · exact Or.inr (ind_false (by rw [b]; decide))
  exact Or.inl (ind_false b)

theorem slant_bound (i : Indices 3 n s m) : |slant i| ≤ 1 := by
  rw [slant,Pi.add_apply]
  rcases separate i with y|y
  · rw [y,zero_add];exact dir_bound 1 i
  rw [y,add_zero]
  exact dir_bound 0 i

end Panel
end Gap.Sync

end PD3
