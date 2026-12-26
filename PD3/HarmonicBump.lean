module

public import PD3.Abel

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Harmonic

abbrev Coord := Fin 3 → ℝ

def rise (x : Coord) := 1 - ∑ i, (x i)^2
def bump (x : Coord) := max 0 (rise x) ^ 2
def tilt (x : Coord) (i : Fin 3) := -4 * max 0 (rise x) * x i

variable {x y w : Coord} {a : ℝ}

theorem ramp_diff (s t : ℝ) :
    |max 0 t ^ 2 - max 0 s ^ 2 - 2 * max 0 s * (t-s)| ≤ (t-s)^2 := by
  rcases le_total s 0 with g|g <;> rcases le_total t 0 with h|h
  · rw [max_eq_left g,max_eq_left h]
    simpa using sq_nonneg (t-s)
  · rw [max_eq_left g,max_eq_right h]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,sub_zero,
      abs_of_nonneg (sq_nonneg t)]
    exact pow_le_pow_left₀ h (by linarith) _
  · rw [max_eq_right g,max_eq_left h]
    exact abs_le.mpr (by constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos g h])
  rw [max_eq_right g,max_eq_right h]
  exact le_of_eq (by rw [show t^2-s^2-2*s*(t-s) = (t-s)^2 by ring,abs_of_nonneg (sq_nonneg _)])

theorem rise_max (x : Coord) : max 0 (rise x) ≤ 1 := by
  exact max_le zero_le_one (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))

theorem coord_bound (g : 0 < rise x) (i : Fin 3) : |x i| ≤ 1 := by
  have b : x i ^ 2 ≤ ∑ j, (x j)^2 :=
    single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  unfold rise at g
  nlinarith [sq_abs (x i)]

theorem tilt_bound (x : Coord) (i : Fin 3) : |tilt x i| ≤ 4 := by
  rcases le_or_gt (rise x) 0 with a|a
  · simp [tilt,max_eq_left a]
  rw [tilt,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_nonneg (le_max_left ..)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (rise_max x) (by norm_num))
    (coord_bound a i) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem bump_range (x : Coord) : bump x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, (pow_le_pow_left₀ (le_max_left ..) (rise_max x) 2).trans_eq (by norm_num)⟩

theorem inner_bound (h : ∀ i, |x i| ≤ 1/4) : 1 ≤ 2*bump x := by
  have g : (∑ i, (x i)^2) ≤ ∑ _ : Fin 3, ((1:ℝ)/4)^2 :=
    sum_le_sum fun i _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  norm_num at g
  unfold bump rise
  nlinarith [le_max_right 0 (1-∑ i, (x i)^2),
    sq_nonneg (max 0 (1-∑ i, (x i)^2) - 13/16)]

variable (ha : 0 ≤ a) (hu : a ≤ 1) (b : ∀ i, |w i| ≤ 1)
  (e : ∀ i, y i = x i + a*w i)
  (nn : 0 < rise x ∨ 0 < rise y)

include ha hu b e nn in
theorem near_bound (i : Fin 3) : |x i| ≤ 2 := by
  rcases nn with t|t
  · exact (coord_bound t i).trans (by norm_num)
  rw [show x i = y i - a*w i by rw [e];ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg ha]
  linarith only [coord_bound t i,mul_le_mul hu (b i) (abs_nonneg _) zero_le_one]

include ha hu b e nn in
theorem rise_change : |rise y-rise x| ≤ 15*a := by
  rw [rise,rise,sub_sub_sub_cancel_left,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (b := ∑ _ : Fin 3, 5*a) (sum_le_sum fun i _ => ?_) (by simp;ring_nf;exact le_rfl)
  rw [e,show x i ^ 2 - (x i+a*w i)^2 = -(a*w i)*(2*x i+a*w i) by ring,abs_mul,
    abs_neg,abs_mul,abs_of_nonneg ha]
  have h := mul_le_of_le_one_right ha (b i)
  have g := near_bound ha hu b e nn i
  have f := abs_add_le (2*x i) (a*w i)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_pos (by norm_num : (0:ℝ)<2)] at f
  rw [mul_comm 5]
  exact mul_le_mul h (by linarith) (abs_nonneg _) ha

include ha hu b e nn in
theorem tilt_change (i : Fin 3) : |tilt y i - tilt x i| ≤ 124*a := by
  have f : |max 0 (rise y)-max 0 (rise x)| ≤ 15*a := by
    have g := abs_le.mp (rise_change ha hu b e nn)
    apply abs_le.mpr
    have l := le_max_left (0:ℝ) (rise x)
    have r := le_max_left (0:ℝ) (rise y)
    have l' := le_max_right (0:ℝ) (rise x)
    have r' := le_max_right (0:ℝ) (rise y)
    constructor
    · rw [le_sub_comm]
      exact max_le (by linarith) (by linarith)
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  have h := near_bound ha hu b e nn i
  unfold tilt
  rw [e,show -4*max 0 (rise y)*(x i+a*w i) - -4*max 0 (rise x)*x i =
    -4 * ((max 0 (rise y)-max 0 (rise x))*x i + max 0 (rise y)*(a*w i)) by ring,
    abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num : (0:ℝ)≤4)).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (le_max_left (0:ℝ) (rise y)),abs_mul,abs_of_nonneg ha]
  linarith only [mul_le_mul f h (abs_nonneg _) (by positivity),
    mul_le_mul (rise_max y) (mul_le_of_le_one_right ha (b i)) (by positivity) zero_le_one]

end Gap.Harmonic

end PD3
