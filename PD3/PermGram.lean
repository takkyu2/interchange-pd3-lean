module

public import PD3.PermCenter

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Stein
open Equiv
variable {I A : Type} [Fintype I] [Fintype A] {R t v : ℝ}
variable {B δ : ℝ} {G : A → A → ℝ} {u w : A → I → ℝ}

def kernel (f g : I → ℝ) := gram (center f) (center g) / vol I
def sampleGram (f g : I → ℝ) := vol I / (vol I - 1) * gram (center f) (center g)
def quadratic (u : A → I → ℝ) (G : A → A → ℝ) :=
  ∑ a, ∑ b, kernel (u a) (u b) * G a b

theorem kernel_bound {f g : I → ℝ} (a : ∀ i, |f i| ≤ 1) (b : ∀ i, |g i| ≤ 1) :
    |kernel f g| ≤ 4 := by
  apply ave_bound _ (by norm_num)
  intro i
  rw [abs_mul]
  exact (mul_le_mul (center_bound a i) (center_bound b i) (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem quadratic_bound (a : ∀ k i, |u k i| ≤ 1) (b : ∀ i j, |G i j| ≤ B) :
    |quadratic u G| ≤ vol A * (vol A * (4 * B)) := by
  have e : (∑ _ : A, ∑ _ : A, 4 * B) = vol A * (vol A * (4*B)) := by
    simp only [sum_const,nsmul_eq_mul,card_univ,vol]
  rw [← e]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul]
  exact mul_le_mul (kernel_bound (a i) (a j)) (b i j) (abs_nonneg _) (by norm_num)

theorem quadratic_sub (u : A → I → ℝ) (G H : A → A → ℝ) :
    quadratic u G - quadratic u H = quadratic u (fun i j => G i j-H i j) := by
  simp only [quadratic,mul_sub,sum_sub_distrib]

theorem sample_diff (p : 1 < vol I) (f g : I → ℝ) (x : ℝ) :
    sampleGram f g - x =
      (vol I/(vol I-1)) * (gram f g - x) +
        (x - (∑ i, f i) * (∑ i, g i)) / (vol I-1) := by
  unfold sampleGram
  rw [gram_center,← ave_sum f]
  field_simp [(sub_pos.mpr p).ne']
  ring

theorem array_second [DecidableEq I] (p : 1 < vol I) (u w : A → I → ℝ) :
    second (array u w) = quadratic u (fun i j => sampleGram (w i) (w j)) := by
  have b : 0 < vol I := zero_lt_one.trans p
  apply mul_left_cancel₀ (sub_pos.mpr p).ne'
  change ((Fintype.card I:ℝ)-1) * second (array u w) = _
  rw [second_formula (rows u w) (cols u w),array_squares,quadratic]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold kernel sampleGram
  field_simp [(sub_pos.mpr p).ne']

theorem sample_bound (p : 2 ≤ vol I) (wd : 1/(vol I-1) ≤ δ) (d : δ ≤ 1)
    {f g : I → ℝ} {x : ℝ} (b : |x| ≤ B) (e : |gram f g - x| ≤ δ)
    (u : |∑ i, f i| ≤ δ) (v : |∑ i, g i| ≤ δ) :
    |sampleGram f g - x| ≤ (3+B)*δ := by
  have a : 0 < vol I - 1 := by linarith
  have l : 0 ≤ vol I := by linarith
  have c : vol I/(vol I-1) ≤ 2 := (div_le_iff₀ a).mpr (by linarith)
  have r : |x-(∑ i, f i)*(∑ i, g i)| ≤ B+1 :=
    (abs_sub ..).trans (add_le_add b (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (u.trans d)).trans (v.trans d)))
  rw [sample_diff (by linarith) f g x]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (div_nonneg l a.le),div_eq_mul_one_div (x - _),
    abs_mul,abs_of_nonneg (one_div_pos.mpr a).le]
  exact (add_le_add (mul_le_mul c e (abs_nonneg _) (by norm_num))
    (mul_le_mul r wd (one_div_pos.mpr a).le ((abs_nonneg _).trans r))).trans_eq (by ring)

theorem shift_bound (a : ∀ k i, |u k i| ≤ 1) (b : ∀ k, |∑ i, w k i| ≤ δ) :
    |shift u w| ≤ vol A * δ := by
  have e : vol A * δ = ∑ _ : A, δ := by rw [sum_const,card_univ,nsmul_eq_mul]; rfl
  rw [e]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul (ave_bound (a k) zero_le_one) (b k) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _)



def factor (A : Type) [Fintype A] (B : ℝ) := vol A * (vol A * (4 * (3+B)))

theorem limit_variance [DecidableEq I] (p : 2 ≤ vol I) (wd : 1/(vol I-1) ≤ δ)
    (d : δ ≤ 1) (a : ∀ k i, |u k i| ≤ 1) (b : ∀ i j, |G i j| ≤ B)
    (e : ∀ i j, |gram (w i) (w j) - G i j| ≤ δ) (t : ∀ k, |∑ i, w k i| ≤ δ) :
    |second (array u w) - quadratic u G| ≤ factor A B * δ := by
  rw [array_second (by linarith),quadratic_sub]
  exact (quadratic_bound a (fun i j => sample_bound p wd d (b i j) (e i j)
    (t i) (t j))).trans_eq (by unfold factor; ring)


end Stein

end PD3
