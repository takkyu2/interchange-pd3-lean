module

public import PD3.AxisClosure
public import PD3.Contrast

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real Stein Marks Blocks VectorOrder Gap Gap.Wind
variable {θ K c s : ℝ} {v w : R3} {k n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {ρ : Equiv.Perm I} {b : I → R3}

def tone (v : R3) (_ : Fin 1) := v

def boost (v : R3) : R3 := fun d => √2 * v d

def strength (K : ℝ) (v : R3) := K * scalar v v

def stage (S : Finset I) (ρ : Equiv.Perm I) :=
  props S ρ 1 0 * (1-props S ρ 1 0)

def largest (S : Finset I) (ρ : Equiv.Perm I) := fractions S ρ 1 0

def height (v : R3) (S : Finset I) (ρ : Equiv.Perm I) (b : I → R3) :=
  rankTotal S ρ (project (tone v) b)

theorem boost_scalar (v y : R3) : scalar (boost v) y = √2 * scalar v y := by
  unfold scalar boost
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc ..

theorem boost_strength (v : R3) (K : ℝ) : strength K (boost v) = 2*strength K v := by
  rw [strength,boost_scalar,strength]
  have e : scalar v (boost v) = scalar (boost v) v :=
    sum_congr rfl fun _ _ => mul_comm ..
  rw [e,boost_scalar,← mul_assoc (√2) (√2),mul_self_sqrt (by norm_num)]
  ring

theorem strength_nn (p : 0 ≤ K) (v : R3) : 0 ≤ strength K v :=
  mul_nonneg p (sum_nonneg fun _ _ => mul_self_nonneg _)

omit [Fintype I] [DecidableEq I] in
theorem boost_product (v : R3) (S : Finset I) (b : I → R3) :
    productAt (boost v) (boost v) S b = 2 * productAt v v S b := by
  unfold productAt
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [boost_scalar,mul_mul_mul_comm,mul_self_sqrt (by norm_num)]

theorem boost_height (v : R3) (S : Finset I) (ρ : Equiv.Perm I) (b : I → R3) :
    height (boost v) S ρ b = √2 * height v S ρ b := by
  simp only [height,rankTotal,project,tone,boost_scalar,mul_sum]

theorem stage_quad (v : R3) (S : Finset I) (ρ : Equiv.Perm I) (b : I → R3) :
    bridgeQuad (props S ρ 1) (matrix S (project (tone v) b)) = stage S ρ * productAt v v S b := by
  simp only [bridgeQuad,Fin.sum_univ_one,ite_true,stage,productAt,matrix,project,tone]
  ring

theorem atom (v : R3) (x : (Fin 1 → ℝ) → ℝ) (S : Finset I)
    (ρ : Equiv.Perm I) (a : I → ℝ) (b : I → R3) :
    discrepancy (tone v) x S ρ a b =
      cos (height v S ρ b + x (fractions S ρ 1)) -
      damp (stage S ρ * productAt v v S b) * cos (x (fractions S ρ 1)) := by
  rw [Blocks.discrepancy,trial,forecast,stage_quad]; rfl


def contrastTest (θ c : ℝ) (v : R3) : Test I :=
  fun S ρ _ b => contrast (shrink θ c (largest S ρ)) (height v S ρ b)

def defectPhase (θ c : ℝ) (v : R3) : Test I :=
  fun S ρ _ b => damp (stage S ρ * productAt v v S b) - shrink θ c (largest S ρ)

def phaseLoss (θ c : ℝ) (v : R3) : Test I :=
  fun S ρ x b => (defectPhase θ c v S ρ x b)^2 / 4

def tuning (θ c : ℝ) (p : Fin 1 → ℝ) := arccos (shrink θ c (p 0))

theorem test_small (θ c : ℝ) (v : R3) :
    VectorOrder.Small (contrastTest (I := I) θ c v) 1 :=
  fun _ _ _ _ => contrast_norm (damp_range _) _

theorem defect_small (θ c : ℝ) (v : R3) :
    VectorOrder.Small (defectPhase (I := I) θ c v) 1 := by
  intro S ρ x b
  obtain ⟨p,q⟩ := damp_range (stage S ρ * productAt v v S b)
  have h : shrink θ c (largest S ρ) ∈ Set.Icc 0 1 := damp_range _
  rw [defectPhase,abs_le]
  constructor <;> linarith only [h.1,h.2,p,q]

theorem phaseLoss_small (θ c : ℝ) (v : R3) :
    VectorOrder.Small (phaseLoss (I := I) θ c v) 1 := by
  intro S ρ x b
  have h := abs_le.mp (defect_small θ c v S ρ x b)
  rw [phaseLoss,abs_of_nonneg (by positivity)]
  nlinarith [h.1,h.2]

theorem top_difference (θ c : ℝ) (v : R3) (S : Finset I)
    (ρ : Equiv.Perm I) (a : I → ℝ) (b : I → R3) :
    contrastTest θ c v S ρ a b - phaseLoss θ c v S ρ a b =
      (Blocks.discrepancy (tone (boost v)) (fun _ => 0) S ρ a b -
        Blocks.discrepancy (tone v) (tuning θ c) S ρ a b -
        Blocks.discrepancy (tone v) (fun p => -tuning θ c p) S ρ a b)/4 := by
  rw [atom,atom,atom,boost_product,boost_height,mul_left_comm (stage S ρ) 2]
  exact contrast_split (t := shrink θ c (largest S ρ)) (damp_range _) _ _


end Detect

end PD3
