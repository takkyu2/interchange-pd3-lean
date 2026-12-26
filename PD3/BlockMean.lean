module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Dyadic
open Real
variable {f : ℕ → ℝ} {i k t x : ℕ}

/-- The mean of the values of f on a block of 2^i consecutive integers. -/
def block (f : ℕ → ℝ) (x i : ℕ) := (∑ a ∈ range (2^i), f (x+a)) / (2:ℝ)^i

theorem split_block (f : ℕ → ℝ) (x i : ℕ) :
    block f x (i+1) = (block f x i + block f (x+2^i) i)/2 := by
  unfold block
  rw [pow_succ, mul_two,sum_range_add,pow_succ,← add_div,div_div]
  simp only [Nat.add_assoc]

theorem cs_shift (f : ℕ → ℝ) (x i : ℕ) :
    (2:ℝ)^i * (block f (x+2^i) i - block f x i)^2 ≤
      ∑ a ∈ range (2^i), (f (x+a+2^i) - f (x+a))^2 := by
  let g := fun a => f (x+a+2^i) - f (x+a)
  have u := sum_mul_sq_le_sq_mul_sq (range (2^i)) (fun _ => (1:ℝ)) g
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,card_range,mul_one,Nat.cast_pow,
    Nat.cast_ofNat] at u
  rw [block,block,← sub_div,← sum_sub_distrib]
  simp_rw [Nat.add_right_comm x (2^i)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^i by positivity)
  refine le_trans (le_of_eq ?_) u
  unfold g
  field_simp

variable {w : ℕ → ℕ → ℝ}

theorem block_bound (p : ∀ i a, 0 ≤ w i a)
    (b : ∀ a, a+2^i ≤ t → (f (a+2^i) - f a)^2 ≤ (2:ℝ)^i * w i a)
    (d : x+2^(i+1) ≤ t+1) :
    |block f (x+2^i) i - block f x i| ≤ √(∑ a ∈ range t, w i a) := by
  rw [pow_succ,mul_two] at d
  have y := (cs_shift f x i).trans (sum_le_sum fun a h =>
    b (x+a) (by have := mem_range.mp h; omega))
  rw [← mul_sum] at y
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  have g : Set.InjOn (fun a => x+a) (range (2^i) : Finset ℕ) :=
    (add_right_injective x).injOn
  refine (le_of_mul_le_mul_left y (by positivity)).trans ?_
  rw [← sum_image (f := w i) g]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => p i a)
  intro z hz
  obtain ⟨a,h,rfl⟩ := mem_image.mp hz
  exact mem_range.mpr (by have := mem_range.mp h; omega)

end Dyadic

end PD3
