module

public import PD3.ResolMass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3



open Toth34 Toth34.Readers Toth34.Route
namespace Current
namespace Resol
open Damped
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {P A : Finset S} {x y z : S} {r t a b : ℝ}

omit [DecidableEq S] [Fintype S] in
theorem weight_sq (A : Finset S) (w v : S → ℝ) (m : 0 ≤ r)
    (h : ∀ z ∈ A, 0 ≤ w z) (l : r * ∑ z ∈ A, w z ≤ 1) :
    (r * ∑ z ∈ A, w z * v z)^2 ≤ r * ∑ z ∈ A, w z * v z^2 := by
  let U := r * ∑ z ∈ A, w z * v z
  have e := mul_le_mul_of_nonneg_left (sum_le_sum (s := A) fun z hz =>
    (show 2*U*(w z*v z) ≤ U^2*w z + w z*v z^2 by
      linarith only [mul_nonneg (h z hz) (sq_nonneg (U - v z))])) m
  simp only [sum_add_distrib,← mul_sum, mul_left_comm r (2*U),
    mul_add,mul_left_comm r (U^2)] at e
  have b := mul_le_mul_of_nonneg_left l (sq_nonneg U)
  change U^2 ≤ _
  change 2*U*U ≤ _ at e
  linarith only [e,b]

theorem reg_product {H u v e B : ℝ} (d : 0 < a) (w : 0 ≤ H) (b : 0 ≤ u) (c : 0 ≤ v)
    (l : |e| * H ≤ B) (f : |e| * u ≤ B) (g : |e| * v ≤ B) (k : |e| * a ≤ B) :
    H * (e * (u - v))^2 ≤ 8 * B^2 * (reg a v - reg a u)^2 := by
  have i : 0 ≤ B := (mul_nonneg (abs_nonneg _) w).trans l
  have j : |e| * (u + v + 2*a) ≤ 4*B := by linarith only [f,g,k]
  have y := mul_le_mul l j (by positivity) i
  rw [mul_pow,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (reg_change d b c) (mul_nonneg w (sq_nonneg e))).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_mul_mul_comm,← sq, sq_abs] at y
  linarith only [y]

def mix (r : ℝ) (A : Finset S) (H U e : S → ℝ) :=
  r * ∑ z ∈ A, H z * (e z * U z)

omit [DecidableEq S] [Fintype S] in
theorem mix_comm (r : ℝ) (A : Finset S) (H U e : S → ℝ) :
    mix r A H U e = mix r A U H e := by
  unfold mix
  congr 1
  exact sum_congr rfl fun _ _ => by ring

variable {B C D : ℝ} {H U W e f : S → ℝ}

omit [DecidableEq S] [Fintype S] in
theorem mix_change (d : 0 < a) (m : 0 ≤ r)
    (h : ∀ z ∈ A, 0 ≤ H z) (u : ∀ z ∈ A, 0 ≤ U z) (v : ∀ z ∈ A, 0 ≤ W z)
    (l : r * ∑ z ∈ A, H z ≤ 1)
    (b : ∀ z ∈ A, |e z| * H z ≤ B ∧ |e z| * U z ≤ B ∧ |e z| * W z ≤ B ∧ |e z| * a ≤ B) :
    (mix r A H U e - mix r A H W e)^2 ≤
      8 * B^2 * (r * ∑ z ∈ A, (reg a (W z) - reg a (U z))^2) := by
  simp only [mix,← mul_sub,← sum_sub_distrib]
  apply (weight_sq A H (fun z => e z * (U z - W z)) m h l).trans
  rw [mul_left_comm (8 * B^2),mul_sum (a := 8 * B^2)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z t => ?_) m
  obtain ⟨w₁,w₂,w₃,w₄⟩ := b z t
  exact reg_product d (h z t) (u z t) (v z t) w₁ w₂ w₃ w₄

omit [DecidableEq S] [Fintype S] in
theorem mix_cost (m : 0 ≤ r) (cc : 0 ≤ C)
    (h : ∀ z ∈ A, 0 ≤ H z) (v : ∀ z ∈ A, 0 ≤ W z)
    (o : r * ∑ z ∈ A, H z * W z ≤ D)
    (g : ∀ z ∈ A, |e z - f z| ≤ C) :
    |mix r A H W e - mix r A H W f| ≤ C * D := by
  simp only [mix,← mul_sub,← sum_sub_distrib,← sub_mul]
  rw [abs_mul,abs_of_nonneg m]
  apply le_trans _ (mul_le_mul_of_nonneg_left o cc)
  rw [mul_left_comm C, mul_sum (a := C)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun z t => ?_)) m
  rw [abs_mul, abs_mul,abs_of_nonneg (h z t),abs_of_nonneg (v z t),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (g z t) (v z t)) (h z t)


theorem split_sq (a b c : ℝ) : (a-b)^2 ≤ 2*(a-c)^2 + 2*(b-c)^2 := by
  linarith only [sq_nonneg (a+b-2*c)]

omit [DecidableEq S] [Fintype S] in
theorem mix_step (d : 0 < a) (m : 0 ≤ r) (cc : 0 ≤ C)
    (h : ∀ z ∈ A, 0 ≤ H z) (u : ∀ z ∈ A, 0 ≤ U z) (v : ∀ z ∈ A, 0 ≤ W z)
    (l : r * ∑ z ∈ A, H z ≤ 1)
    (b : ∀ z ∈ A, |e z| * H z ≤ B ∧ |e z| * U z ≤ B ∧ |e z| * W z ≤ B ∧ |e z| * a ≤ B)
    (o : r * ∑ z ∈ A, H z * W z ≤ D)
    (g : ∀ z ∈ A, |f z - e z| ≤ C) :
    (mix r A H U e - mix r A H W f)^2 ≤
      16 * B^2 * (r * ∑ z ∈ A, (reg a (W z) - reg a (U z))^2) + 2*(C * D)^2 := by
  have k := mix_change d m h u v l b
  have q := mix_cost m cc h v o g
  have y := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at y
  apply (split_sq _ _ (mix r A H W e)).trans
  linarith only [k,y]

end Resol
end Current

end PD3
