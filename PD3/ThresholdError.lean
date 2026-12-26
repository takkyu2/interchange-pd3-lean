module

public import PD3.CumulativeGrid

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind
variable {k j q n : ℕ} {t u v d a b η H L x y : ℝ} {P : ℝ → Prop}

def envelope (η : ℝ) := 32 + 6 * (1/η)

theorem envelope_ge (p : 0 < η) : 32 ≤ envelope η := by
  unfold envelope
  exact le_add_of_nonneg_right (by positivity)

theorem residual_bounds (h : t ∈ Set.Icc (0:ℝ) 1) :
    |massTerm t| ≤ 7 ∧ |firstTerm t| ≤ 6 := by
  unfold massTerm firstTerm
  obtain ⟨l,r⟩ := h
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

theorem residual_diff (h : t ∈ Set.Icc (0:ℝ) 1) (g : u ∈ Set.Icc (0:ℝ) 1) :
    |massTerm t-massTerm u| ≤ 4*|t-u| ∧ |firstTerm t-firstTerm u| ≤ 6*|t-u| := by
  rw [show massTerm t - massTerm u = (4-3*(t+u))*(t-u) by unfold massTerm; ring,
    show firstTerm t - firstTerm u = (6*(t+u-1))*(t-u) by unfold firstTerm; ring,
    abs_mul,abs_mul]
  obtain ⟨l,r⟩ := h
  obtain ⟨a,b⟩ := g
  constructor <;> apply mul_le_mul_of_nonneg_right _ (abs_nonneg _) <;>
    rw [abs_le] <;> constructor <;> linarith

theorem linear_diff (h : t ∈ Set.Icc (0:ℝ) 1) (g : u ∈ Set.Icc (0:ℝ) 1)
    (b : y ∈ Set.Icc (0:ℝ) 1) :
    |massTerm u + firstTerm u*y - (massTerm t + firstTerm t*x)| ≤
      10*|t-u| + 6*|x-y| := by
  rw [show massTerm u + firstTerm u*y - (massTerm t + firstTerm t*x) =
    -((massTerm t-massTerm u) + (firstTerm t-firstTerm u)*y + firstTerm t*(x-y))
    by ring,abs_neg]
  have a := residual_diff h g
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · rw [abs_mul,abs_of_nonneg b.1]
    linarith only [a.1,a.2,mul_le_of_le_one_right (abs_nonneg (firstTerm t-firstTerm u)) b.2]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (residual_bounds h).2 (abs_nonneg _)

theorem snappedCut_range (h : v ∈ Set.Icc (0:ℝ) 1) (p : 0 < k) :
    snappedCut v k ∈ Set.Icc (0:ℝ) 1 := by
  rw [snappedCut,Set.mem_Icc,div_le_one (by positivity)]
  exact ⟨by positivity,Nat.cast_le.mpr (cut_le h k)⟩

theorem snappedCut_error (h : v ∈ Set.Icc (0:ℝ) 1) (p : 0 < k) :
    |v-snappedCut v k| ≤ 1/(k:ℝ) := by
  have a : 0 < (k:ℝ) := by positivity
  rw [snappedCut,gridCut,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ a).mpr
    (Nat.floor_le (mul_nonneg h.1 a.le)))),sub_le_iff_le_add,← add_div,le_div_iff₀ a,add_comm]
  exact (Nat.lt_floor_add_one _).le

def thresholdPay (η d t : ℝ) (P : ℝ → Prop) (x : ℝ) :=
  d*(ind (P x) - massTerm t - firstTerm t*x) / envelope η

theorem score_bound (h : t ∈ Set.Icc (0:ℝ) 1) (hd : |d| ≤ 1)
    (b : 0 ≤ x) (F : Prop) :
    |d*(ind F - massTerm t - firstTerm t*x)| ≤ 8 + 6*x := by
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hd).trans
    ((abs_sub ..).trans (add_le_add ((abs_sub ..).trans ?_) ?_))
  · obtain ⟨a,z⟩ := ind_mem F
    rw [abs_of_nonneg a]
    linarith only [z,(residual_bounds h).1]
  rw [abs_mul,abs_of_nonneg b]
  exact mul_le_mul_of_nonneg_right (residual_bounds h).2 b

theorem step_bd (p : 0 < η) (h : v ∈ Set.Icc (0:ℝ) 1) (hd : |d| ≤ 1)
    (k j : ℕ) : |stepWeight (envelope η) d v k j| ≤ 1 := by
  have q := envelope_ge p
  have o : 0 < envelope η := by linarith
  unfold stepWeight
  split
  · rename_i e
    have u : (1:ℝ) < k := by exact_mod_cast e.1
    have a : 0 < (k:ℝ) := by linarith
    have b : j/(k:ℝ) ≤ 1 := (div_le_one a).mpr (Nat.cast_le.mpr e.2)
    have g := score_bound (snappedCut_range h (by omega : 0 < k)) hd
      (show 0 ≤ (j:ℝ)/k by positivity) (j ≤ gridCut v k)
    rw [abs_div,abs_of_pos o,div_le_one o]
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (show (0:ℝ) ≤ 8/k by positivity)]
    linarith only [q,g,b,div_le_self (by norm_num : (0:ℝ) ≤ 8) u.le]
  simp

theorem threshold_bd (p : 0 < η) (h : t ∈ Set.Icc (0:ℝ) 1) (hd : |d| ≤ 1)
    (b : x ∈ Set.Icc (0:ℝ) (1/η)) : |thresholdPay η d t P x| ≤ 1 := by
  have o : 0 < envelope η := by linarith only [envelope_ge p]
  rw [thresholdPay,abs_div,abs_of_pos o,div_le_one o]
  unfold envelope
  linarith only [score_bound h hd b.1 (P x),b.2]

end Marks

end PD3
