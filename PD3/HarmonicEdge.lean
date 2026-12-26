module

public import PD3.HarmonicCurve

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Harmonic

variable {r d c u v : ℝ} {x y w : Coord}
variable (hr : 1 ≤ r) (hd : 0 ≤ d) (hu : d ≤ 1)

include hr hd hu in
theorem drift_error (sh : Shift r x y w c) (h : closeBy x y) (u v : ℝ) :
    (bump x - bump y)*cap r d v + (∑ i, w i * spur r d x u i) ≤
      1000*d*(c+(v-u)^2) := by
  rcases sh.2 h with ⟨rfl,rfl⟩|⟨l,b,e⟩
  · have := sh.1
    simp only [sub_self,Pi.zero_apply,zero_mul,sum_const_zero,add_zero]
    positivity
  have p := zero_lt_one.trans_le hr
  have a := inv_nonneg.mpr p.le
  have g := curvature a (inv_le_one_of_one_le₀ hr) b e h
  have s : (bump x - bump y + r⁻¹*linear x w)*cap r d v ≤ 924*d := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul g (cap_bound p.le hd hu v) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring

  have t : r⁻¹*linear x w*(cap r d u - cap r d v) ≤ 48*d*|v-u| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg a,abs_sub_comm]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (linear_bound b x) a)
      (cap_lip p.le hd u v) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring
  have z : (∑ i, w i * spur r d x u i) = r⁻¹*linear x w*cap r d u := by
    simp only [linear,spur,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [z]
  have j : 2*|v-u| ≤ 1+(v-u)^2 := by nlinarith only [sq_nonneg (|v-u|-1),sq_abs (v-u)]
  linarith only [s,t,mul_le_mul_of_nonneg_left j hd,mul_le_mul_of_nonneg_left l hd,hd,
    mul_nonneg hd (sq_nonneg (v-u))]

def debit (x y : Coord) (c u v : ℝ) :=
  if closeBy x y then c + (v-u)^2 else 0

def edgeLoss (r d : ℝ) (x : Coord) (u v : ℝ) :=
  bump x * (clip (d*r) v - clip (d*r) u)^2

include hr hd hu in
theorem jump_error (sh : Shift r x y w c) (u v : ℝ) :
    edgeLoss r d x u v + (∑ i, w i * spur r d x u i) ≤
      bump y * cap r d v - bump x * cap r d u -
      bump x * slope r d u * (v-u) + 1001*d*debit x y c u v := by
  by_cases h : closeBy x y
  · rw [debit,ite_eq_left h,edgeLoss]
    have g := bump_range x
    linarith only [drift_error hr hd hu sh h u v, mul_nonneg hd sh.1,
      mul_le_mul_of_nonneg_left (cap_diff (zero_le_one.trans hr) hd u v) g.1,
      mul_le_mul_of_nonneg_right g.2 (mul_nonneg hd (sq_nonneg (v-u)))]
  have a : rise x ≤ 0 ∧ rise y ≤ 0 := by simpa [closeBy] using h
  simp [edgeLoss,bump,max_eq_left a.1,max_eq_left a.2,debit,h,spur_zero a.1]

include hr hd hu in
theorem jump_cost (sh : Shift r x y w c) (u v : ℝ) (i : Fin 3) :
    (spur r d y v i - spur r d x u i)^2 ≤ 500000*d^2*debit x y c u v := by
  by_cases h : closeBy x y
  · rw [debit,ite_eq_left h]
    exact spur_cost hr hd hu sh h u v i
  have a : rise x ≤ 0 ∧ rise y ≤ 0 := by simpa [closeBy] using h
  simp [spur_zero a.1,spur_zero a.2,debit,h]

end Gap.Harmonic

end PD3
