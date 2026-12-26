module

public import PD3.ObservationLaw

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace ArcRoot
open Blocks PD3.Normal
open scoped BoundedContinuousFunction
variable {s K θ : ℝ} {k n l : ℕ} {r : Fin l → Fin k} {u : Fin l → unitInterval}
  {ζ : Fin l → R3} {α : Fin k → ℝ} {β : ℝ}

def slices (r : Fin l → Fin k) (u : Fin l → unitInterval) :
    C(Observation k, (Fin k → ℝ) × (Fin l → R3)) :=
  ⟨fun o => (fun i => (o i).1,fun j => (o (r j)).2 (u j)),by fun_prop⟩

def FDD (s K : ℝ) : Prop :=
  ∀ k l (r : Fin l → Fin k) (u : Fin l → unitInterval)
    (φ : (Fin k → ℝ) × (Fin l → R3) →ᵇ ℝ),
    Tendsto (fun n => ∫ o, φ (slices r u o) ∂observation s n k) atTop
      (𝓝 (∫ z, φ (slices r u (limiting (theta 3 s) K k z)) ∂target))

def oscTest (r : Fin l → Fin k) (u : Fin l → unitInterval)
    (ζ : Fin l → R3) (α : Fin k → ℝ) (β : ℝ) : Reader k :=
  fun x f => Real.cos ((∑ j, scalar (ζ j) (f (r j) (u j))) + phase α β x)

theorem osc_light : Light (oscTest r u ζ α β) := fun _ _ => Real.abs_cos_le_one _

theorem osc_cont : Continuous (read (oscTest r u ζ α β)) := by
  unfold read oscTest scalar phase
  fun_prop

theorem osc_stable : Stable (oscTest r u ζ α β) (vol (Fin l) * Blocks.radius ζ + slope α) := by
  intro x y f g e p a c
  have z := radius_pos ζ
  refine (Real.abs_cos_sub_cos_le ..).trans ?_
  rw [add_sub_add_comm,add_mul,mul_assoc]
  refine (abs_add_le ..).trans (add_le_add (sum_lip (by positivity) (fun j => ?_) univ)
    (phase_lip a α β))
  exact project_lip (b := fun i => f (r i) (u i)) (c := fun i => g (r i) (u i)) ζ p
    (fun i => c _ _) j j

def PathFourier (s K : ℝ) : Prop :=
  ∀ k l (r : Fin l → Fin k) (u : Fin l → unitInterval) (ζ : Fin l → R3)
    (α : Fin k → ℝ) (β : ℝ),
    Tendsto (fun n => testAt s n k (read (oscTest r u ζ α β))) atTop
      (𝓝 (∫ z, read (oscTest r u ζ α β) (limiting (theta 3 s) K k z) ∂target))

theorem finite_dim (h : PathFourier s K) : FDD s K := by
  intro k l r u φ
  let x := fun o : Observation k => (slices r u o).1
  let y := fun o : Observation k => (slices r u o).2
  have c : Measurable x := (slices r u).continuous.measurable.fst
  have d : Measurable y := (slices r u).continuous.measurable.snd
  have e := limiting_measurable (theta 3 s) K k
  refine levy_rank (Pn := fun n => observation s n k) (P' := target)
    (fun _ => c) (fun _ => d) (c.comp e) (d.comp e) ?_ φ
  intro ζ α β
  refine (h k l r u ζ α β).congr' (Eventually.of_forall fun n => ?_)
  exact (observation_eq s n osc_cont.measurable (read_bound osc_light)).symm

end ArcRoot

end PD3
