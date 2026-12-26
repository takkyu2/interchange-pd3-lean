module

public import PD3.BandVisits

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Real
variable {j : ℕ}

theorem rings_exp (hs : 0 < s) (u : Bond3) (p : u ∈ bonds 3 n) :
    Integrable (fun ω => exp (rings u (history s n ω))) (law 3 s) ∧
    (∫ ω, exp (rings u (history s n ω)) ∂law 3 s) = exp (s*(exp 1-1)) := by
  have q : (∑ e ∈ bonds 3 n, exp (ind (e = u))) =
      ((bonds 3 n).card:ℝ) + (exp 1-1) := by
    have y (e : Bond3) : exp (ind (e = u)) = 1 + if e = u then exp 1-1 else 0 := by
      by_cases h : e = u <;> simp [ind,h]
    simp only [y,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    rw [sum_eq_single_of_mem u p]
    · simp
    exact fun _ _ h => ite_eq_right h
  refine word_series hs n (fun w => exp (rings u w)) (fun _ => (exp_pos _).le) _ ?_
  intro k
  induction k with
  | zero => simp [words,rings]
  | succ k ih =>
    rw [sum_words,pow_succ']
    simp only [rings,exp_add,← mul_sum,ih,← sum_mul,q]

theorem move_exp (hs : 0 < s) (x : Point 3 n) :
    Integrable (fun ω => exp (moves n (history s n ω) x.val)) (law 3 s) ∧
    (∫ ω, exp (moves n (history s n ω) x.val) ∂law 3 s) = jumpExp s := by
  have t := score_exponential hs n (fun z => (1:ℝ) * (PD3.radius z : ℝ)) (by simp) x.property
  have f : logMoment (fun z => (1:ℝ) * (PD3.radius z : ℝ)) = 6*(exp 1 - 1) := by
    simp [logMoment]
    ring
  simp_rw [moves_score,f,one_mul,show s*(6*(exp 1-1)) = 6*s*(exp 1-1) by ring] at t
  exact t

theorem point_moments (F : List Bond3 → ℝ) (C : ℝ)
    (p : ∀ w, 0 ≤ F w)
    (t : Integrable (fun ω => exp (F (history s n ω))) (law 3 s) ∧
      (∫ ω, exp (F (history s n ω)) ∂law 3 s) = C) (j : ℕ) :
    Integrable (fun ω => F (history s n ω)^j) (law 3 s) ∧
      (∫ ω, F (history s n ω)^j ∂law 3 s) ≤ j.factorial * C := by
  have b (ω) : F (history s n ω)^j ≤ (j.factorial:ℝ) * exp (F (history s n ω)) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (j.factorial:ℝ))).mp
      (pow_div_factorial_le_exp _ (p _) _)
  have i := (t.1.const_mul (j.factorial:ℝ)).mono'
    (history_measurable s n (fun w => (F w)^j)).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (pow_nonneg (p _) _)]; exact b ω)
  exact ⟨i,(integral_mono i (t.1.const_mul _) b).trans_eq (by rw [integral_const_mul,t.2])⟩

def clockMom (s : ℝ) (k : ℕ) := (k.factorial:ℝ) * exp (s*(exp 1-1))

def stepMom (s : ℝ) (k : ℕ) := (k.factorial:ℝ)*jumpExp s

theorem clock_mom (hs : 0 < s) (y : Point 3 n) (k : ℕ) :
    Integrable (fun ω => (rings (y.val,d) (history s n ω))^k) (law 3 s) ∧
    (∫ ω, (rings (y.val,d) (history s n ω))^k ∂law 3 s) ≤ clockMom s k :=
  point_moments _ _ (rings_nn _) (rings_exp hs _ (bonds_mem.mpr y.property)) k

theorem step_mom (hs : 0 < s) (x : Point 3 n) (k : ℕ) :
    Integrable (fun ω => (moves n (history s n ω) x.val:ℝ)^k) (law 3 s) ∧
    (∫ ω, (moves n (history s n ω) x.val:ℝ)^k ∂law 3 s) ≤ stepMom s k :=
  point_moments (fun w => (moves n w x.val:ℝ)) _ (fun _ => Nat.cast_nonneg _) (move_exp hs x) k


def cubics (s : ℝ) (k : Fin 3) (x : Point 3 n) (ω : Ω) :=
  64*rings (x.val,k) (history s n ω)^3 + (moves n (history s n ω) x.val:ℝ)^3

def cubicCost (s : ℝ) := 64*clockMom s 3 + stepMom s 3

theorem cubic_bound (hs : 0 < s) (x : Point 3 n) :
    Integrable (cubics s d x) (law 3 s) ∧ (∫ ω, cubics s d x ω ∂law 3 s) ≤ cubicCost s := by
  have a := clock_mom d hs x 3
  have b := step_mom hs x 3
  refine ⟨(a.1.const_mul _).add b.1,?_⟩
  unfold cubics
  rw [integral_add (a.1.const_mul _) b.1,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left a.2 (by norm_num)) b.2

variable {b x y z : ℝ}

theorem score_cut (p : 0 < b) (u : |x| ≤ 4*y) :
    x^2 ≤ b*|x| + 64*y^3/b := by
  have h := abs_nonneg x
  have m : 0 ≤ y := by linarith
  rw [← sq_abs]
  by_cases v : |x| ≤ b
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [_root_.sq]
    gcongr
  have z : |x|^2*b ≤ (4*y)^3 := by
    calc
      _ ≤ |x|^2*|x| := by gcongr; exact (not_le.mp v).le
      _ = |x|^3 := (pow_succ ..).symm
      _ ≤ _ := by gcongr
  rw [mul_pow] at z
  apply le_add_of_nonneg_of_le (by positivity)
  exact (le_div_iff₀ p).mpr (by norm_num at z ⊢; exact z)

theorem move_cut (p : 0 < b) (u : 0 ≤ x) (v : x ≤ 1) (m : 0 ≤ y) :
    b*(x*y) ≤ b^2*x + y^3/b := by
  by_cases h : y ≤ b
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [_root_.sq,mul_assoc _ b x,mul_comm x]
    gcongr
  have a := (not_le.mp h).le
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ p,show y^3 = y*(1*y)*y by ring]
  gcongr


end CurrentBand
end Gap

end PD3
