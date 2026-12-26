module

public import PD3.BlockMean

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Dyadic
open Real
variable {f : ℕ → ℝ} {i k t x : ℕ}

variable {q : ℕ → ℝ}

theorem point_from_block (p : ∀ i < k, ∀ x, x+2^(i+1) ≤ t+1 →
    |block f (x+2^i) i - block f x i| ≤ q i)
    (d : x+2^k ≤ t+1) {a : ℕ} (u : x ≤ a) (v : a < x+2^k) :
    2 * |f a - block f x k| ≤ ∑ i ∈ range k, q i := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at v
    simp [show a = x by omega,block]
  | succ k ih =>
    have h := p k (by omega) x d
    have p' := fun i (b : i < k) => p i (by omega)
    rw [sum_range_succ,split_block]
    rw [pow_succ,mul_two] at d v
    rw [abs_le] at h
    rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul,abs_le]
    by_cases y : a < x+2^k
    · have z := ih p' (x := x) (by omega) u y
      rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul,abs_le] at z
      constructor <;> linarith only [z,h]
    have z := ih p' (x := x+2^k) (by omega) (by omega) (by omega)
    rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul,abs_le] at z
    constructor <;> linarith only [z,h]

/-- Overlapping blocks keep every charged starting point in the
original interval, including at a closing edge. -/
theorem chain (p : ∀ i < k, ∀ x, x+2^(i+1) ≤ t+1 →
    |block f (x+2^i) i - block f x i| ≤ q i)
    (d : 2^k ≤ t+1) (w : t+1 < 2^(k+1)) :
    |f t - f 0| ≤ 2 * ∑ i ∈ range k, q i := by
  let x := t+1-2^k
  rw [pow_succ,mul_two] at w
  have h : 0 < 2^k := by positivity
  have a : x < 2^k := by unfold x; omega
  have b : x ≤ t := by unfold x; omega
  have y : x+2^k = t+1 := Nat.sub_add_cancel d
  have y₁ := point_from_block p (x := x) y.le b (by omega)
  have y₂ := point_from_block p (x := x) y.le (a := x) le_rfl (by omega)
  have y₃ := point_from_block p (x := 0) (by omega) (a := x) (Nat.zero_le _) (by omega)
  have y₄ := point_from_block p (x := 0) (by omega) (a := 0) le_rfl (by omega)
  have l := abs_sub_le (f t) (f x) (f 0)
  have m := abs_sub_le (f t) (block f x k) (f x)
  have n := abs_sub_le (f x) (block f 0 k) (f 0)
  rw [abs_sub_comm (block f x k)] at m
  rw [abs_sub_comm (block f 0 k)] at n
  linarith only [y₁,y₂,y₃,y₄,l,m,n]

end Dyadic

end PD3
