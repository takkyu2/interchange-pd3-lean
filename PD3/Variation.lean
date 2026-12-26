module

public import PD3.DyadicChain

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Dyadic
open Real
variable {f : ℕ → ℝ} {i k t x : ℕ}

variable {w : ℕ → ℕ → ℝ}

/-- A deterministic bound charging only starting times in [0,t).
It can be summed over arbitrarily chosen disjoint intervals. -/
theorem segment (j : ℕ) (d : Nat.log 2 (t+1) ≤ j)
    (p : ∀ i a, 0 ≤ w i a)
    (b : ∀ i a, a+2^i ≤ t → (f (a+2^i) - f a)^2 ≤ (2:ℝ)^i * w i a) :
    (f t - f 0)^2 ≤ 4*j * ∑ a ∈ range t, ∑ i ∈ range j, w i a := by
  let k := Nat.log 2 (t+1)
  let q := fun i => √(∑ a ∈ range t, w i a)
  have g : ∀ i < k, ∀ x, x+2^(i+1) ≤ t+1 →
      |block f (x+2^i) i - block f x i| ≤ q i :=
    fun i _ x e => block_bound p (b i) e
  have l := pow_le_pow_left₀ (abs_nonneg _)
    (chain g (Nat.pow_log_le_self 2 (by omega)) (Nat.lt_pow_succ_log_self (by decide) _)) 2
  rw [sq_abs,mul_pow] at l
  have u := sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1:ℝ)) q
  have e (i) : q i^2 = ∑ a ∈ range t, w i a := sq_sqrt (sum_nonneg fun _ _ => p i _)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,card_range,mul_one,e] at u
  rw [sum_comm]
  refine l.trans ?_
  rw [show (2:ℝ)^2 = 4 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u.trans (mul_le_mul (Nat.cast_le.mpr d)
    (sum_le_sum_of_subset_of_nonneg (range_mono d) (fun i _ _ => sum_nonneg fun a _ => p i a))
    (sum_nonneg fun i _ => sum_nonneg fun a _ => p i a) (by positivity))) (by norm_num)

end Dyadic

end PD3
