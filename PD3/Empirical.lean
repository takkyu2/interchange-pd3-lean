module

public import PD3.Projection
public import PD3.OrbitForecast

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {S : Finset I} {ρ : Equiv.Perm I} {b c : I → R3} {u : ℝ}

open Stein Real
variable {x : (Fin k → ℝ) → ℝ} {δ : ℝ}

def matrix (S : Finset I) (w : Fin k → I → ℝ) (i j : Fin k) := ∑ l ∈ S, w i l * w j l
def clamped (ζ : Fin k → R3) (b : I → R3) (i : Fin k) (l : I) :=
  truncateAt 1 (project ζ b i l)

omit [Fintype I] [DecidableEq I] in
theorem matrix_bound (S : Finset I) (ζ : Fin k → R3) (b : I → R3) (i j : Fin k) :
    |matrix S (project ζ b) i j| ≤ radius ζ ^ 2 * mass2 S b := by
  have a : |matrix S (project ζ b) i j| ≤
      ∑ l ∈ S, (project ζ b i l ^ 2 + project ζ b j l ^ 2) / 2 := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l _ => ?_)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (project ζ b i l + project ζ b j l),
      sq_nonneg (project ζ b i l - project ζ b j l)]
  rw [← sum_div,sum_add_distrib] at a
  linarith only [a,project_energy ζ b S i,project_energy ζ b S j]

omit [DecidableEq I] in
theorem clamped_eq (p : 0 ≤ δ) (d : δ ≤ 1) (a : radius ζ ^ 2 * risk S b ≤ δ ^ 2) :
    clamped ζ b = project ζ b := by
  funext i l
  refine truncate_id (le_of_sq_le_sq ?_ zero_le_one)
  rw [sq_abs]
  have h := (project_at ζ b S i l).trans a
  exact h.trans (pow_le_pow_left₀ p d 2)

def residual (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ) : Test I :=
  fun S ρ _ b => trial S x (project ζ b) ρ - forecast S x (matrix S (clamped ζ b)) ρ

theorem residual_small (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ) :
    Small (residual (I := I) ζ x) 2 := by
  intro S ρ _ b
  exact (abs_sub ..).trans ((add_le_add (abs_cos_le_one _) (forecast_le ..)).trans_eq (by norm_num))

theorem rank_local (x : (Fin k → ℝ) → ℝ) (h : 1 ≤ u) (p : u+1 ≤ (S.card:ℝ))
    (a : radius ζ ^ 2 * risk S b ≤ (1/u)^2) (v : I → ℝ) :
    |(shuffle S).E (fun ρ => residual ζ x S ρ v b)| ≤
      fee (Fin k) (radius ζ ^ 2 * mass2 S b) * (1/u) := by
  have y := zero_lt_one.trans_le h
  have z := (one_div_pos.mpr y).le
  have e : 1/u ≤ 1 := one_div_le_one_div_of_le (by norm_num) h |>.trans_eq (div_one _)
  simp only [residual,clamped_eq z e a,Law.sub]
  refine rank_approx (by linarith) (one_div_le_one_div_of_le y (by linarith))
    e (matrix_bound S ζ b) (mul_nonneg (sq_nonneg _) (mass2_nn ..)) ?_ ?_ ?_ _
  · intro i j
    rw [matrix,sub_self,abs_zero]
    exact z
  · intro i
    exact le_of_sq_le_sq (by rw [sq_abs]; exact (project_net ζ b S i).trans a) z
  intro i l _
  exact le_of_sq_le_sq (by rw [sq_abs]; exact (project_at ζ b S i l).trans a) z


theorem fee_bound (A : Type) [Fintype A] {z : ℝ} (a : 0 ≤ z) :
    fee A z ≤ fee A 1 * (1+z) := by
  have x : 0 ≤ fee A 0 := fee_nn A le_rfl
  have y : fee A 1 * (1+z) - fee A z = (fee A 1 - fee A 0) + fee A 0 * z := by
    unfold fee Stein.factor
    ring
  have v : fee A 0 ≤ fee A 1 := by
    unfold fee Stein.factor vol
    gcongr <;> norm_num
  exact sub_nonneg.mp (y.symm ▸ add_nonneg (sub_nonneg.mpr v) (mul_nonneg x a))

theorem rank_error (x : (Fin k → ℝ) → ℝ) (h : 1 ≤ u) (v : I → ℝ)
    (ζ : Fin k → R3) (b : I → R3) (S : Finset I) :
    |(shuffle S).E (fun ρ => residual ζ x S ρ v b)| ≤
      fee (Fin k) 1 * (1/u) * (1+radius ζ ^ 2 * mass2 S b) +
      (2 * u^2 * radius ζ^2) * risk S b + 2 * ind ((S.card:ℝ) < u+1) := by
  have p := zero_lt_one.trans_le h
  have a := risk_nn S b
  have c := mul_nonneg (sq_nonneg (radius ζ)) (mass2_nn S b)
  have f := fee_nn (Fin k) zero_le_one
  have d : 0 ≤ fee (Fin k) 1 * (1/u) * (1+radius ζ ^ 2 * mass2 S b) :=
    mul_nonneg (mul_nonneg f (one_div_pos.mpr p).le) (by linarith)
  have i := (ind_mem ((S.card:ℝ) < u+1)).1
  have e := (abs_mean (shuffle S) fun ρ => residual_small ζ x S ρ v b).trans_eq (Law.const ..)
  by_cases l : (S.card:ℝ) < u+1
  · rw [ind_true l,mul_one]
    exact e.trans (le_add_of_nonneg_left (add_nonneg d (by positivity)))
  by_cases z : radius ζ ^ 2 * risk S b ≤ (1/u)^2
  · refine (rank_local x h (not_lt.mp l) z v).trans
      (le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) i)))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact (mul_le_mul_of_nonneg_right (fee_bound _ c) (one_div_pos.mpr p).le).trans_eq (by ring)
  have y := not_le.mp z
  rw [div_pow,one_pow,div_lt_iff₀ (by positivity)] at y
  linarith only [e,d,i,y]


end Blocks

end PD3
