module

public import PD3.StopFactor

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace Damped
variable {A U V Z : Finset S} {r : ℝ} {x y : S}

def info (x : ℝ) := -(x * Real.log x)

theorem info_nonneg {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : 0 ≤ info x :=
  neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos a (Real.log_nonpos a b))

theorem info_bound {x M : ℝ} (a : 0 ≤ x) (m : 1 ≤ M) :
    info x ≤ x*Real.log M + 1/M := by
  have p : 0 < M := by linarith
  rcases a.eq_or_lt with r|r
  · rw [← r]; simp [info]; positivity
  have d := Real.log_le_sub_one_of_pos (show 0 < (1/M)/x by positivity)
  rw [Real.log_div (by positivity) r.ne',Real.log_div one_ne_zero p.ne',Real.log_one] at d
  have e := mul_le_mul_of_nonneg_left d a
  rw [mul_sub x (1/M/x),mul_div_cancel₀ _ r.ne'] at e
  unfold info
  linarith

theorem root_square {x y : ℝ} (a : 0 ≤ x) (b : 0 < y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤
      -info x - x*Real.log y - x + y := by
  rcases a.eq_or_lt with e|e
  · rw [← e]
    simp [info,Real.sq_sqrt b.le]
  have d := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt y / Real.sqrt x by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt b.le,Real.log_sqrt a] at d
  have m := mul_le_mul_of_nonneg_left d a
  have h : x * (Real.sqrt y / Real.sqrt x) = Real.sqrt x * Real.sqrt y := by
    rw [mul_div_assoc',div_eq_iff (by positivity)]
    rw [mul_right_comm,← pow_two,Real.sq_sqrt a]
  rw [mul_sub x (Real.sqrt y/Real.sqrt x),h] at m
  rw [sub_sq,Real.sq_sqrt a,Real.sq_sqrt b.le,info]
  linarith

theorem root_mean {Ω : Type*} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ)
    (n : ∀ w, 0 ≤ f w) {y r : ℝ} (b : 0 ≤ y) (d : 0 ≤ r)
    (e : μ.E f = y + r*y) :
    μ.E (fun w => (Real.sqrt (f w) - Real.sqrt y)^2) ≤
      info y + r*info y - μ.E (fun w => info (f w)) := by
  rcases b.eq_or_lt with k|k
  · have p (w) (g : 0 < μ.mass w) : f w = 0 := by
      rw [← k,mul_zero,add_zero] at e
      exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (μ.nonneg i) (n i))).mp e w (mem_univ _))).resolve_left g.ne'
    rw [← k,μ.congr_on (g := fun _ => 0) (fun w h => by simp [p w h]),
      μ.congr_on (f := fun w => info (f w)) (g := fun _ => 0)
        (fun w h => by simp [p w h,info])]
    simp [Law.const,info]
  refine (μ.mono (fun w => root_square (n w) k)).trans ?_
  rw [Law.add,Law.sub,Law.sub,Law.mul_const,Law.const,e]
  have h : μ.E (fun w => -info (f w)) = -μ.E (fun w => info (f w)) := by
    simp [Law.E]
  rw [h]
  unfold info
  linarith only [mul_nonneg d b]

end Damped

end Current

end PD3
