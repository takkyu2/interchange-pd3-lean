module

public import PD3.HarmonicBump
public import PD3.HarmonicHuber

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Harmonic

variable {x y w : Coord} {a : ℝ}

variable (ha : 0 ≤ a) (hu : a ≤ 1) (b : ∀ i, |w i| ≤ 1)
  (e : ∀ i, y i = x i + a*w i)
  (nn : 0 < rise x ∨ 0 < rise y)

def linear (x w : Coord) := ∑ i, tilt x i*w i

include b in
theorem linear_bound (x : Coord) : |linear x w| ≤ 12 := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b := ∑ _ : Fin 3, (4:ℝ))
    (sum_le_sum fun i _ => ?_) (by norm_num))
  rw [abs_mul]
  exact (mul_le_mul (tilt_bound x i) (b i) (abs_nonneg _) (by norm_num)).trans_eq
    (by norm_num)

include ha hu b e nn in
theorem curvature : |bump x - bump y + a*linear x w| ≤ 231*a^2 := by
  have h : 0 ≤ ∑ i, (w i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have l : (∑ i, (w i)^2) ≤ 3 := by
    refine le_trans (b := ∑ _ : Fin 3, (1:ℝ)^2) (sum_le_sum fun i _ => ?_) (by norm_num)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (b i) 2
  have t := (ramp_diff (rise x) (rise y)).trans
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) (rise_change ha hu b e nn) 2 :
      _ ≤ (15*a)^2)
  have z : a*linear x w = 2*max 0 (rise x)*(rise y - rise x) +
      2*max 0 (rise x)*a^2*(∑ i, (w i)^2) := by
    simp only [linear,tilt,rise,sub_sub_sub_cancel_left,← sum_sub_distrib,mul_sum,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [e]
    ring
  have h' : 0 ≤ 2*max 0 (rise x)*a^2*(∑ i, (w i)^2) := by positivity
  rw [z,bump,bump]
  have s := mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rise_max x) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg a))
    l h (by positivity)
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp t).1,(abs_le.mp t).2,s,h']

variable {r d c u v : ℝ}
def spur (r d : ℝ) (x : Coord) (u : ℝ) (i : Fin 3) :=
  r⁻¹ * tilt x i * cap r d u

def closeBy (x y : Coord) := 0 < rise x ∨ 0 < rise y

def Shift (r : ℝ) (x y w : Coord) (c : ℝ) :=
  0 ≤ c ∧ (closeBy x y → ((x = y ∧ w = 0) ∨
    (1 ≤ c ∧ (∀ i, |w i| ≤ 1) ∧ ∀ i, y i = x i + r⁻¹*w i)))

variable (hr : 1 ≤ r) (hd : 0 ≤ d) (hu₀ : d ≤ 1)

theorem spur_zero (h : rise x ≤ 0) (r d u : ℝ) (i : Fin 3) : spur r d x u i = 0 := by
  simp [spur,tilt,max_eq_left h]

include hr hd in
theorem same_gradient (x : Coord) (u v : ℝ) (i : Fin 3) :
    |spur r d x v i - spur r d x u i| ≤ 16*d*|v-u| := by
  have p := zero_lt_one.trans_le hr
  rw [spur,spur,← mul_sub,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr p)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (tilt_bound x i) (by positivity))
    (cap_lip p.le hd u v) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

include hr hd hu₀ in
theorem move_gradient {i : Fin 3} (g : |tilt y i - tilt x i| ≤ 124*r⁻¹) (v : ℝ) :
    |spur r d y v i - spur r d x v i| ≤ 496*d := by
  have p := zero_lt_one.trans_le hr
  rw [spur,spur,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr p)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left g (by positivity))
    (cap_bound p.le hd hu₀ v) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

include hr hd hu₀ in
theorem spur_cost (sh : Shift r x y w c) (h : closeBy x y) (u v : ℝ) (i : Fin 3) :
    (spur r d y v i - spur r d x u i)^2 ≤
      500000*d^2*(c+(v-u)^2) := by
  have p := zero_lt_one.trans_le hr
  have m : (spur r d y v i - spur r d x v i)^2 ≤ (496*d)^2*c := by
    rcases sh.2 h with ⟨rfl,_⟩|⟨l,b,e⟩
    · rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) sh.1
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) l)
    have t := tilt_change (inv_nonneg.mpr p.le) (inv_le_one_of_one_le₀ hr) b e h i
    simpa using pow_le_pow_left₀ (abs_nonneg _) (move_gradient hr hd hu₀ t v) 2
  have n : (spur r d x v i - spur r d x u i)^2 ≤ (16*d)^2*(v-u)^2 := by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (same_gradient hr hd x u v i) 2
  linarith only [n,m,sq_nonneg (spur r d y v i - 2*spur r d x v i + spur r d x u i),
    mul_nonneg (sq_nonneg d) sh.1,mul_nonneg (sq_nonneg d) (sq_nonneg (v-u))]

end Gap.Harmonic

end PD3
