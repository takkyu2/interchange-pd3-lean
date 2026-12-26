module

public import PD3.BatchPeak
public import PD3.OrderQuartic

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s C A H B : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}
  {W : Finset I → ℕ → ℝ}

section
omit [Fintype I] [DecidableEq I]

theorem Z_nn (S : Finset I) (y : I → ℝ) : 0 ≤ Z S y :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem fourth_nn (S : Finset I) (y : I → ℝ) : 0 ≤ quartic S y :=
  sum_nonneg fun _ _ => by positivity

theorem cubic_estimate (S : Finset I) (y : I → ℝ) :
    |2*T S y*cube S y| ≤ T S y^2*Z S y + quartic S y := by
  rw [cube,Z,quartic,mul_sum,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (T S y*y i-y i^2),sq_nonneg (T S y*y i+y i^2)]

theorem fourth_le (S : Finset I) (y : I → ℝ) (h : ∀ i ∈ S, y i^2 ≤ A) :
    quartic S y ≤ A * Z S y := by
  rw [Z,mul_sum]
  refine sum_le_sum fun i hi => ?_
  exact (show y i^4 = y i^2 * y i^2 by ring).le.trans
    (mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _))

theorem fourth_diag (S : Finset I) (y : I → ℝ) :
    quartic S y ≤ Z S y * Z S y :=
  fourth_le S y (fun _ a => single_le_sum (f := fun i => y i^2) (fun _ _ => sq_nonneg _) a)

end

def sizeSq (S : Finset I) (y : I → ℝ) := Z S y + T S y^2

def err4 (S : Finset I) (y : I → ℝ) :=
  24 * (shuffle S).E (fun σ => (moment S (fun _ => 1) σ y)^2) - 13*Z S y^2

theorem err4_control (S : Finset I) (y : I → ℝ)
    (p : 0 ≤ A) (h : quartic S y ≤ A * Z S y) :
    |err4 S y| ≤ 18 * sizeSq S y * (T S y^2 + A) := by
  rw [err4,second_energy,sizeSq,abs_le]
  obtain ⟨a,b⟩ := abs_le.mp (cubic_estimate S y)
  have d := fourth_nn S y
  have u := mul_nonneg p (Z_nn S y)
  have v := mul_nonneg p (sq_nonneg (T S y))
  have g := mul_nonneg (Z_nn S y) (sq_nonneg (T S y))
  constructor <;> linarith only [a,b,d,u,v,g,h,sq_nonneg (T S y^2)]


def rejoined (S : Finset I) (y : I → ℝ) (d : ℕ) :=
  (shuffle S).E (fun σ => (moment S (fun _ => 1) σ y)^d)

theorem size_second (S : Finset I) (y : I → ℝ) :
    sizeSq S y ^ 2 ≤ 4 * rejoined S y 2 := by
  rw [sizeSq,← mean_energy,mul_pow]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (Probe.mean_sq (shuffle S)
    (fun σ => moment S (fun _ => 1) σ y)) (by norm_num : (0:ℝ) ≤ 4)

theorem size_fourth (S : Finset I) (y : I → ℝ) :
    sizeSq S y ^ 4 ≤ 16 * rejoined S y 4 := by
  have a := pow_le_pow_left₀ (sq_nonneg _) (size_second S y) 2
  rw [← pow_mul,mul_pow] at a
  have h := Probe.mean_sq (shuffle S) (fun σ => (moment S (fun _ => 1) σ y)^2)
  simp only [← pow_mul] at h
  rw [show (4:ℝ)^2 = 16 by norm_num] at a
  exact a.trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 16))

theorem err4_square (S : Finset I) (y : I → ℝ) :
    err4 S y^2 ≤ (324 * (1 + 16 * rejoined S y 4)) * (T S y^2 + highEntry y) := by
  have c := Z_nn S y
  have g := err4_control S y c (fourth_diag S y)
  have d := err4_control S y (highEntry_nn y) (fourth_le S y (fun _ _ => entry_le ..))
  have p : 0 ≤ sizeSq S y := add_nonneg c (sq_nonneg _)
  have t := mul_le_mul g d (abs_nonneg _) ((abs_nonneg _).trans g)
  rw [← pow_two,sq_abs,add_comm _ (Z S y)] at t
  have u : sizeSq S y^3 ≤ 1+16*rejoined S y 4 := by
    have h := size_fourth S y
    rcases le_total (sizeSq S y) 1 with e|e
    · exact (pow_le_one₀ p e).trans (le_add_of_nonneg_right ((by positivity : 0 ≤ sizeSq S y^4).trans h))
    exact (pow_le_pow_right₀ e (by decide : 3 ≤ 4)).trans (h.trans (le_add_of_nonneg_left zero_le_one))
  refine t.trans ?_
  change 18 * sizeSq S y * sizeSq S y * (18 * sizeSq S y * _) ≤ _
  refine le_trans (le_of_eq (show _ = 324 * sizeSq S y ^ 3 * (T S y^2 + highEntry y) by ring)) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num))
    (add_nonneg (sq_nonneg _) (highEntry_nn _))

end Marks

end PD3
