module

public import PD3.PeakTrace

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Grid
namespace Gap
namespace Tent

variable {X : Type} [DecidableEq X] [Fintype X] {G : Ground X}
  {N J j k r R : ℕ} (C : Chart 3 N G)

def mass (r : ℕ) := ∑ k ∈ range r, (2*(k:ℝ)+1)^3

theorem mass_formula (r : ℕ) : mass r = 2*(r:ℝ)^4 - r^2 := by
  induction r with
  | zero => simp [mass]
  | succ r ih =>
    unfold mass at *
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem mass_lower (b : 0 < r) : (r:ℝ)^4 ≤ mass r := by
  have a : (1:ℝ) ≤ r := by exact_mod_cast Nat.succ_le_of_lt b
  rw [mass_formula]
  linarith only [pow_le_pow_right₀ a (show 2 ≤ 4 by decide)]

theorem mass_pos (b : 0 < r) : 0 < mass r := lt_of_lt_of_le (by positivity) (mass_lower b)

def coef (r : ℕ) : ℝ := r / mass r
def weight (G : Ground X) (r : ℕ) (x y : X) := coef r * peak G r x y
def convolve (G : Ground X) (f : X → ℝ) (r : ℕ) (x : X) :=
  (∑ y, peak G r x y * f y) / mass r

theorem coef_le (b : 0 < r) : 0 ≤ coef r ∧ coef r ≤ 1 / (r:ℝ)^3 := by
  have p := mass_pos b
  unfold coef
  refine ⟨by positivity,(div_le_div_iff₀ p (by positivity)).mpr ?_⟩
  rw [← pow_succ',one_mul]
  exact mass_lower b

omit [Fintype X] [DecidableEq X] in
theorem weight_bound (b : 0 < r) (x y : X) :
    0 ≤ weight G r x y ∧ weight G r x y ≤ 1 / (r:ℝ)^2 := by
  have k := coef_le b
  have q := bounds (G := G) r x y
  refine ⟨mul_nonneg k.1 q.1,(mul_le_mul k.2 q.2 q.1 (by positivity)).trans_eq ?_⟩
  field_simp

omit [Fintype X] [DecidableEq X] in
theorem weight_off {x y : X} (b : r ≤ G.dist x y) : weight G r x y = 0 := by
  simp [weight,peak,Nat.sub_eq_zero_of_le b]

omit [Fintype X] [DecidableEq X] in
theorem weight_slope (p : 0 < r) (x : X) {e : Bond X} (b : e ∈ G.edges) :
    |weight G r x e.x - weight G r x e.y| ≤ 1 / (r:ℝ)^3 := by
  rw [weight,weight,← mul_sub,abs_mul,abs_of_nonneg (coef_le p).1]
  exact (mul_le_of_le_one_right (coef_le p).1 (slope r x b)).trans (coef_le p).2

omit [DecidableEq X] in
theorem weight_sum (f : X → ℝ) (r : ℕ) (x : X) :
    ∑ y, weight G r x y * f y = r * convolve G f r x := by
  simp only [weight,coef,mul_assoc,← mul_sum,convolve]
  ring

end Tent
end Gap

end PD3
