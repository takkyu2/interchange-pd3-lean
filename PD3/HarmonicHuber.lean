module

public import PD3.Abel

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Harmonic

variable {x y t r d z : ℝ}

def clip (t x : ℝ) := max (-t) (min x t)
def huber (t x : ℝ) := 2*clip t x*x - (clip t x)^2

theorem clip_range (a : 0 ≤ t) (x : ℝ) : |clip t x| ≤ t :=
  abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_right ..)⟩

theorem clip_eq (b : |x| ≤ t) : clip t x = x := by
  rw [clip,min_eq_left (abs_le.mp b).2,max_eq_right (abs_le.mp b).1]

theorem clip_pos (a : 0 ≤ t) (b : t ≤ x) : clip t x = t := by
  rw [clip,min_eq_right b,max_eq_right (by linarith)]

theorem clip_neg (a : 0 ≤ t) (b : x ≤ -t) : clip t x = -t := by
  rw [clip,min_eq_left (by linarith),max_eq_left b]

theorem clip_project (v : |z| ≤ t) (x : ℝ) :
    (x-clip t x)*(clip t x-z) ≥ 0 := by
  obtain ⟨h,l⟩ := abs_le.mp v
  rcases le_total x (-t) with b|b
  · rw [clip_neg (by linarith) b]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr b) (sub_nonpos.mpr h)
  rcases le_total x t with u|u
  · rw [clip_eq (abs_le.mpr ⟨b,u⟩),sub_self,zero_mul]
  rw [clip_pos (by linarith) u]
  exact mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)

theorem huber_diff (a : 0 ≤ t) (x y : ℝ) :
    (clip t y-clip t x)^2 ≤ huber t y - huber t x - 2*clip t x*(y-x) ∧
    huber t y - huber t x - 2*clip t x*(y-x) ≤ (y-x)^2 := by
  have g := clip_project (clip_range a x) y
  have h := clip_project (clip_range a y) x
  unfold huber
  constructor <;> nlinarith only [g,h,sq_nonneg (y-x-(clip t y-clip t x))]

theorem huber_slope (a : 0 ≤ t) (x y : ℝ) :
    |huber t y - huber t x| ≤ 2*t*|y-x| := by
  have w (x y : ℝ) : huber t x-huber t y ≤ 2*t*|y-x| := by
    refine le_trans ?_ ((le_abs_self _).trans ?_ : -(2*clip t x*(y-x)) ≤ _)
    · linarith only [(huber_diff a x y).1,sq_nonneg (clip t y-clip t x)]
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (clip_range a _) (by norm_num)) (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [w x y],by rw [abs_sub_comm]; exact w y x⟩

/-- The linear tails cancel exactly. Curvature is bounded below by -2d. -/
def cap (r d x : ℝ) := huber (d*r) x - d*huber r x
def slope (r d x : ℝ) := 2*clip (d*r) x - d*(2*clip r x)

theorem cap_diff (a : 0 ≤ r) (b : 0 ≤ d) (x y : ℝ) :
    (clip (d*r) y-clip (d*r) x)^2 ≤
      cap r d y - cap r d x - slope r d x*(y-x) + d*(y-x)^2 := by
  unfold cap slope
  linarith only [(huber_diff (mul_nonneg b a) x y).1,
    mul_le_mul_of_nonneg_left (huber_diff a x y).2 b]

theorem cap_lip (a : 0 ≤ r) (b : 0 ≤ d) (x y : ℝ) :
    |cap r d y - cap r d x| ≤ 4*d*r*|y-x| := by
  rw [cap,cap,sub_sub_sub_comm,← mul_sub]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg b]
  exact (add_le_add (huber_slope (mul_nonneg b a) x y)
    (mul_le_mul_of_nonneg_left (huber_slope a x y) b)).trans_eq (by ring)

theorem cap_same (a : 0 ≤ r) (b : 0 ≤ d) (c : d ≤ 1) (x : ℝ) :
    cap r d x = cap r d (clip r x) := by
  have g : d*r ≤ r := mul_le_of_le_one_left a c
  have t := mul_nonneg b a
  rcases le_total x (-r) with e|e
  · unfold cap huber
    rw [clip_neg a e,clip_neg a le_rfl,clip_neg t (show x ≤ -(d*r) by linarith),
      clip_neg t (show -r ≤ -(d*r) by linarith)]
    ring
  rcases le_total x r with f|f
  · rw [clip_eq (abs_le.mpr ⟨e,f⟩)]
  unfold cap huber
  rw [clip_pos a f,clip_pos a le_rfl,clip_pos t (g.trans f),clip_pos t g]
  ring

theorem cap_bound (a : 0 ≤ r) (b : 0 ≤ d) (c : d ≤ 1) (x : ℝ) :
    |cap r d x| ≤ 4*d*r^2 := by
  have z : cap r d 0 = 0 := by
    unfold cap huber
    rw [clip_eq (by simpa using mul_nonneg b a : |(0:ℝ)| ≤ d*r),
      clip_eq (by simpa using a : |(0:ℝ)| ≤ r)]
    ring
  have l := cap_lip a b 0 (clip r x)
  rw [z,sub_zero,sub_zero,← cap_same a b c] at l
  exact (l.trans (mul_le_mul_of_nonneg_left (clip_range a _) (by positivity))).trans_eq
    (by ring)

end Gap.Harmonic

end PD3
