module

public import PD3.NormalPhase
public import PD3.BridgePositive

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Normal
open ProbabilityTheory Blocks
variable {J : Type} [Fintype J] {k n : ℕ} {K θ s : ℝ} {p : ℕ → ℝ}

def pathKernel (p : ℕ → ℝ) (r : J → ℕ) (u : J → unitInterval) (i j : J) :=
  (if r i = r j then p (r i) * min (u i : ℝ) (u j : ℝ) else 0) -
    p (r i) * p (r j) * (u i : ℝ) * (u j : ℝ)

def pathQuad (p : ℕ → ℝ) (r : J → ℕ) (u : J → unitInterval) (G : J → J → ℝ) :=
  ∑ i, ∑ j, pathKernel p r u i j * G i j

theorem path_projection (hK : 0 ≤ K) (x : ∀ i, 0 ≤ p i) (y : HasSum p 1)
    (r : J → ℕ) (u : J → unitInterval) (ζ : J → R3) (b : ℝ) :
    (∫ w, Real.cos ((∑ i, scalar (ζ i) (bridge K p w (r i) (u i))) + b) ∂wiener) =
      Real.exp (-pathQuad p r u (fun i j => K * scalar (ζ i) (ζ j))/2) * Real.cos b := by
  have t := process_phase (process_gaussian K x)
    (fun t => coordinate_mean K x t.1 t.2.1 t.2.2)
    (fun i : J × Fin 3 => (r i.1,u i.1,i.2)) (fun i => ζ i.1 i.2) b
  simp only [scalarProcess,coordinate_cov hK x y,Fintype.sum_prod_type] at t
  refine t.trans ?_
  congr 4
  unfold pathQuad
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold cov pathKernel scalar
  simp only [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_eq_single d]
  · rw [ite_eq_left rfl]; ring
  · intro e _ h
    rw [ite_eq_right (Ne.symm h),mul_zero,mul_zero]
  simp

theorem end_quad (p : ℕ → ℝ) (G : Fin k → Fin k → ℝ) :
    pathQuad p Fin.val (fun _ => 1) G = bridgeQuad (fun i => p i.val) G := by
  simp only [pathQuad,pathKernel,bridgeQuad,Fin.val_inj,show ((1:unitInterval):ℝ) = 1 from rfl,
    min_self,mul_one]

theorem end_projection (hK : 0 ≤ K) (x : ∀ i, 0 ≤ p i) (y : HasSum p 1)
    (ζ : Fin k → R3) (b : ℝ) :
    (∫ w, Real.cos ((∑ i, scalar (ζ i) (bridge K p w i.val 1)) + b) ∂wiener) =
      Real.exp (-bridgeQuad (fun i => p i.val) (isotropic K ζ)/2) * Real.cos b := by
  rw [← end_quad]
  exact path_projection hK x y Fin.val (fun _ => 1) ζ b

end Normal

end PD3
