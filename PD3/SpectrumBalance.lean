module

public import PD3.SpectrumBackup

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}

def weight (n τ e : ℕ) (A : ℝ) := 1 + tolerance e n * (τ+2:ℝ)*A*(4*(e+1:ℝ))

def normal (n d τ e : ℕ) (K M A : ℝ) :=
  tolerance e n * (τ+2:ℝ)*M*A*(1+base K d τ)

def penalty (n τ e : ℕ) (V K M : ℝ) :=
  tolerance e n * (τ+2:ℝ)*M*risk V K

def balance (n d τ e : ℕ) (V K M A : ℝ) (P Q : Prop) :=
  normal n d τ e K M A * V + penalty n τ e V K M * (ind P + ind Q)

variable {n : ℕ} {A B₁ V S W U : ℝ} {P Q : Prop}

theorem weight_one (n τ e : ℕ) (p : 0 ≤ A) : 1 ≤ weight n τ e A := by
  have := zero_le_one.trans (tolerance_one e n)
  exact le_add_of_nonneg_right (by positivity)

theorem normal_pos (n d τ e : ℕ) (K : ℝ) (m : 0 ≤ M) (p : 0 ≤ A) :
    0 ≤ normal n d τ e K M A := by
  have := zero_le_one.trans (tolerance_one e n)
  unfold normal base
  positivity

theorem penalty_pos (n τ e : ℕ) (K : ℝ) (m : 0 ≤ M) (v : 0 ≤ V) :
    0 ≤ penalty n τ e V K M := by
  have := zero_le_one.trans (tolerance_one e n)
  have := risk_pos v K
  unfold penalty
  positivity

theorem balance_pos (n d τ e : ℕ) (K : ℝ) (m : 0 ≤ M) (p : 0 ≤ A) (v : 0 ≤ V) (P Q : Prop) :
    0 ≤ balance n d τ e V K M A P Q :=
  add_nonneg (mul_nonneg (normal_pos n d τ e K m p) v)
    (mul_nonneg (penalty_pos n τ e K m v) (add_nonneg (ind_mem _).1 (ind_mem _).1))

theorem absorb (m : 0 < M) (u : 0 ≤ S) (x : weight n τ e (A+B₁) ≤ M)
    (p : M*W ≤ invoice M K d τ e V S A (risk V K * ind P))
    (q : M*U ≤ invoice M K d τ e V S B₁ (risk V K * ind Q)) :
    tolerance e n * (W + U) ≤ balance n d τ e V K M (A+B₁) P Q + S := by
  have w := mul_le_mul_of_nonneg_left (add_le_add p q) (zero_le_one.trans (tolerance_one e n))
  have z := mul_le_mul_of_nonneg_right x u
  apply (mul_le_mul_iff_right₀ m).mp
  unfold weight at z
  unfold invoice charge at w
  unfold balance normal penalty
  linarith only [w,z,u]

end Spectrum
end Gap

end PD3
