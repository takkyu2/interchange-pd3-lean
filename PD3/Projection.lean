module

public import PD3.VectorBound

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {S : Finset I} {ρ : Equiv.Perm I} {b c : I → R3} {u : ℝ}

def radius (ζ : Fin k → R3) := 1 + ∑ j, ∑ d, |ζ j d|
def scalar (x v : R3) : ℝ := ∑ d, x d * v d
def project (ζ : Fin k → R3) (b : I → R3) (i : Fin k) (j : I) := scalar (ζ i) (b j)

theorem radius_one (ζ : Fin k → R3) : 1 ≤ radius ζ :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem radius_pos (ζ : Fin k → R3) : 0 < radius ζ := zero_lt_one.trans_le (radius_one ζ)

theorem scalar_bound {v : R3} (i : Fin k) (r : 0 ≤ u) (a : ∀ d, |v d| ≤ u) :
    |scalar (ζ i) v| ≤ radius ζ * u := by
  have b : ∑ d, |ζ i d| ≤ radius ζ :=
    (single_le_sum (f := fun i => ∑ d, |ζ i d|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right b r))
  rw [sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (a d) (abs_nonneg _)

omit [Fintype I] [DecidableEq I] in
theorem project_lip (ζ : Fin k → R3) (r : 0 ≤ u) (a : ∀ i d, |b i d - c i d| ≤ u)
    (j : Fin k) (i : I) : |project ζ b j i - project ζ c j i| ≤ radius ζ * u := by
  have y := scalar_bound (ζ := ζ) (v := fun d => b i d - c i d) j r (a i)
  simpa only [project,scalar,mul_sub,sum_sub_distrib] using y

omit [Fintype I] [DecidableEq I] in
theorem sum_project (ζ : Fin k → R3) (b : I → R3) (j : Fin k) (S : Finset I) :
    ∑ i ∈ S, project ζ b j i = scalar (ζ j) (fun d => ∑ i ∈ S, b i d) := by
  unfold project scalar
  rw [sum_comm]; simp only [← mul_sum]

omit [Fintype I] [DecidableEq I] in
theorem project_square (ζ : Fin k → R3) (v : R3) (j : Fin k) :
    scalar (ζ j) v ^ 2 ≤ radius ζ ^ 2 * ∑ d, v d ^ 2 := by
  let t := ∑ d, v d ^ 2
  have a : 0 ≤ t := sum_nonneg fun d _ => sq_nonneg _
  have b (d : Fin 3) : |v d| ≤ Real.sqrt t := Real.le_sqrt_of_sq_le
    (by rw [sq_abs]; exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ d))
  have z := pow_le_pow_left₀ (abs_nonneg _) (scalar_bound (ζ := ζ) j (Real.sqrt_nonneg _) b) 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt a] at z


def mass2 (S : Finset I) (b : I → R3) := ∑ d, Z S (fun i => b i d)

def risk (S : Finset I) (b : I → R3) :=
  (∑ d, highEntry (fun i => b i d)) + ∑ d, T S (fun i => b i d) ^ 2

omit [Fintype I] [DecidableEq I] in
theorem mass2_nn (S : Finset I) (b : I → R3) : 0 ≤ mass2 S b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
theorem risk_nn (S : Finset I) (b : I → R3) : 0 ≤ risk S b :=
  add_nonneg (sum_nonneg fun _ _ => highEntry_nn _) (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq I] in
theorem project_at (ζ : Fin k → R3) (b : I → R3) (S : Finset I) (j : Fin k) (i : I) :
    project ζ b j i ^ 2 ≤ radius ζ ^ 2 * risk S b := by
  refine (project_square ζ (b i) j).trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum fun d _ => Marks.entry_le (fun l => b l d) i).trans ?_) (sq_nonneg _))
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq I] in
theorem project_net (ζ : Fin k → R3) (b : I → R3) (S : Finset I) (j : Fin k) :
    (∑ i ∈ S, project ζ b j i)^2 ≤ radius ζ ^ 2 * risk S b := by
  rw [sum_project]
  exact (project_square ..).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sum_nonneg fun _ _ => highEntry_nn _)) (sq_nonneg _))

omit [Fintype I] [DecidableEq I] in
theorem project_energy (ζ : Fin k → R3) (b : I → R3) (S : Finset I) (j : Fin k) :
    ∑ i ∈ S, project ζ b j i ^ 2 ≤ radius ζ ^ 2 * mass2 S b := by
  refine (sum_le_sum fun i _ => project_square ζ (b i) j).trans_eq ?_
  rw [← mul_sum,sum_comm]
  rfl


end Blocks

end PD3
