module

public import PD3.PermVariance

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3


namespace Stein
open Equiv
variable {I A : Type} [Fintype I] [Fintype A] {R t v : ℝ}

def ave (f : I → ℝ) := (∑ i, f i) / vol I
def center (f : I → ℝ) (i : I) := f i - ave f
def gram (f g : I → ℝ) := ∑ i, f i * g i

theorem ave_sum (f : I → ℝ) : vol I * ave f = ∑ i, f i := by
  cases isEmpty_or_nonempty I with
  | inl _ => simp [ave]
  | inr a => exact mul_div_cancel₀ _ (vol_pos I).ne'

theorem sum_center (f : I → ℝ) : ∑ i, center f i = 0 := by
  simp only [center,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [← vol,ave_sum,sub_self]

theorem gram_center (f g : I → ℝ) :
    gram (center f) (center g) = gram f g - ave f * ∑ i, g i := by
  unfold gram
  simp only [show ∀ i, center f i * center g i = f i*g i - ave f*g i - center f i*ave g
    from fun i => by unfold center; ring,sum_sub_distrib,← mul_sum,← sum_mul,sum_center,
    zero_mul,sub_zero]

theorem ave_bound {f : I → ℝ} (h : ∀ i, |f i| ≤ R) (p : 0 ≤ R) :
    |ave f| ≤ R := by
  cases isEmpty_or_nonempty I with
  | inl _ => simpa [ave] using p
  | inr a =>
    rw [ave,abs_div,abs_of_pos (vol_pos I),div_le_iff₀ (vol_pos I)]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]; rfl

theorem center_bound {f : I → ℝ} (h : ∀ i, |f i| ≤ R) (i : I) :
    |center f i| ≤ 2*R :=
  (abs_sub ..).trans ((add_le_add (h i)
    (ave_bound h ((abs_nonneg _).trans (h i)))).trans_eq (two_mul _).symm)

def array (u w : A → I → ℝ) (i j : I) :=
  ∑ a, center (u a) i * center (w a) j

theorem rows (u w : A → I → ℝ) : row0 (array u w) := by
  intro i
  unfold array
  rw [sum_comm]
  simp only [← mul_sum,sum_center,mul_zero,sum_const_zero]

theorem cols (u w : A → I → ℝ) : col0 (array u w) := by
  intro j
  unfold array
  rw [sum_comm]
  simp only [← sum_mul,sum_center,zero_mul,sum_const_zero]

theorem array_sum (u w : A → I → ℝ) : ∑ i, ∑ j, array u w i j = 0 :=
  sum_eq_zero fun i _ => rows u w i

theorem array_bound {u w : A → I → ℝ} (a : ∀ k i, |u k i| ≤ 1)
    (b : ∀ k i, |w k i| ≤ R) (i j : I) :
    |array u w i j| ≤ vol A * (4*R) := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b := ∑ _ : A, 4*R) ?_ ?_)
  · refine sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact (mul_le_mul (center_bound (a k) i) (center_bound (b k) j)
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact le_rfl


theorem four_sums (f : I → I → A → A → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset A))]

theorem array_squares (u w : A → I → ℝ) :
    ∑ i, ∑ j, array u w i j ^ 2 =
    ∑ a, ∑ b, gram (center (u a)) (center (u b)) * gram (center (w a)) (center (w b)) := by
  have e (i j : I) :
      array u w i j ^ 2 = ∑ a, ∑ b, (center (u a) i * center (u b) i) *
        (center (w a) j * center (w b) j) := by
    rw [pow_two,array,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  simp_rw [e]
  rw [four_sums]
  simp only [← mul_sum,← sum_mul,gram]

def fluct (u w : A → I → ℝ) (σ : Perm I) := ∑ a, ∑ i, u a i * w a (σ i)

def shift (u w : A → I → ℝ) := ∑ a, ave (u a) * ∑ j, w a j

theorem array_eq (u w : A → I → ℝ) (σ : Perm I) :
    score (array u w) σ = fluct u w σ - shift u w := by
  unfold score array fluct shift
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have e : ∑ i, w a (σ i) = ∑ i, w a i := Equiv.sum_comp σ _
  have y : ave (w a ∘ σ) = ave (w a) := by unfold ave; rw [← e]; rfl
  have z := gram_center (u a) (w a ∘ σ)
  simp only [gram,center,y,comp_apply,e] at z
  exact z


end Stein

end PD3
