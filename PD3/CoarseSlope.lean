module

public import PD3.CoarseScore

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

/-- Bounds for two evaluations and their difference, at input distance u. -/
def Slope (u A x y : ℝ) := |x| ≤ A ∧ |y| ≤ A ∧ |x-y| ≤ A*u

variable {u A C X Y Z₁ Z₂ : ℝ}
namespace Slope

theorem nn (h : Slope u A X Y) : 0 ≤ A := (abs_nonneg _).trans h.1

theorem fixed (p : 0 ≤ u) (h : |X| ≤ A) : Slope u A X X :=
  ⟨h,h,by rw [sub_self,abs_zero]; exact mul_nonneg ((abs_nonneg _).trans h) p⟩

theorem add (h : Slope u A X Y) (g : Slope u C Z₁ Z₂) :
    Slope u (A+C) (X+Z₁) (Y+Z₂) := by
  refine ⟨(abs_add_le ..).trans (add_le_add h.1 g.1),
    (abs_add_le ..).trans (add_le_add h.2.1 g.2.1),?_⟩
  rw [add_mul,show X+Z₁-(Y+Z₂) = X-Y+(Z₁-Z₂) by ring]
  exact (abs_add_le ..).trans (add_le_add h.2.2 g.2.2)

theorem sub (h : Slope u A X Y) (g : Slope u C Z₁ Z₂) :
    Slope u (A+C) (X-Z₁) (Y-Z₂) := by
  have n : Slope u C (-Z₁) (-Z₂) := by
    simp only [Slope,abs_neg,neg_sub_neg,abs_sub_comm Z₂ Z₁]
    exact g
  simpa only [sub_eq_add_neg] using h.add n

theorem mul (h : Slope u A X Y) (g : Slope u C Z₁ Z₂) :
    Slope u (2*A*C) (X*Z₁) (Y*Z₂) := by
  have d : A*C ≤ 2*A*C := by linarith only [mul_nonneg h.nn g.nn]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.1 g.1 (abs_nonneg _) h.nn).trans d
  · rw [abs_mul]
    exact (mul_le_mul h.2.1 g.2.1 (abs_nonneg _) h.nn).trans d
  rw [show X*Z₁-Y*Z₂ = (X-Y)*Z₁ + Y*(Z₁-Z₂) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h.2.2 g.1 (abs_nonneg _) ((abs_nonneg _).trans h.2.2))
    (mul_le_mul h.2.1 g.2.2 (abs_nonneg _) h.nn)).trans_eq (by ring)

theorem sq (h : Slope u A X Y) : Slope u (2*A*A) (X^2) (Y^2) := by
  simpa only [pow_two] using h.mul h

theorem posPart (h : Slope u A X Y) : Slope u A (max X 0) (max Y 0) := by
  refine ⟨?_,?_,(abs_max_sub_max_le_abs ..).trans h.2.2⟩
  · rw [abs_of_nonneg (le_max_right ..)]
    exact max_le ((le_abs_self _).trans h.1) h.nn
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le ((le_abs_self _).trans h.2.1) h.nn

omit [DecidableEq I] in
theorem sum (S : Finset I) (X Y : I → ℝ) (p : 0 ≤ u) (c : 0 ≤ A)
    (h : ∀ i, Slope u A (X i) (Y i)) :
    Slope u (Fintype.card I*A) (∑ i ∈ S, X i) (∑ i ∈ S, Y i) := by
  have l (f : I → ℝ) {C : ℝ} (d : 0 ≤ C) (g : ∀ i, |f i| ≤ C) :
      |∑ i ∈ S, f i| ≤ Fintype.card I*C := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => g i).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) d
  refine ⟨l X c (fun i => (h i).1),l Y c (fun i => (h i).2.1),?_⟩
  rw [← sum_sub_distrib,mul_assoc]
  exact l _ (mul_nonneg c p) (fun i => (h i).2.2)
end Slope

variable {f g : I → ℝ}

omit [DecidableEq I] in
theorem high_lip (p : 0 ≤ u) (h : ∀ i, Slope u 1 (f i) (g i)) :
    Slope u (2*1*1) (highEntry f) (highEntry g) := by
  have e (i) := (h i).sq
  have v : 0 ≤ (2:ℝ)*1*1*u := by positivity
  rw [Slope,abs_of_nonneg (highEntry_nn f),abs_of_nonneg (highEntry_nn g)]
  refine ⟨highEntry_le (by norm_num) (fun i => (le_abs_self _).trans (e i).1),
    highEntry_le (by norm_num) (fun i => (le_abs_self _).trans (e i).2.1),abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · rw [sub_le_iff_le_add]
    exact highEntry_le (add_nonneg v (highEntry_nn g)) fun i => by
      linarith only [(abs_le.mp (e i).2.2).2,entry_le g i]
  rw [sub_le_iff_le_add]
  exact highEntry_le (add_nonneg v (highEntry_nn f)) fun i => by
    linarith only [(abs_le.mp (e i).2.2).1,entry_le f i]

omit [DecidableEq I] in
theorem shade_zero (S J : Finset I) (e : 1 ≤ f i^2) : shade S J f = 0 := by
  have l : 1 ≤ strain S f := e.trans ((entry_le f i).trans
    (le_add_of_nonneg_left (sq_nonneg _)))
  exact max_eq_right (sub_nonpos.mpr (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (width_one J)) l))

theorem witness_truncate (J : Finset I) (m θ t K : ℝ) (S : Finset I)
    (σ : Perm I) (f : I → ℝ) :
    witness J m θ t K S σ f = witness J m θ t K S σ (truncateAt 1 ∘ f) := by
  by_cases d : ∀ i, |f i| ≤ 1
  · rw [show truncateAt 1 ∘ f = f from funext fun i => truncate_id (d i)]
  push Not at d
  obtain ⟨i,r⟩ := d
  have w : 1 ≤ ((truncateAt 1 ∘ f) i)^2 := by
    rcases lt_abs.mp r with k|k
    · simp [truncateAt,min_eq_right k.le]
    have e : f i ≤ -1 := by linarith
    simp [truncateAt,min_eq_left (show f i ≤ 1 by linarith),max_eq_right e]
  have b : 1 ≤ f i^2 := by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one r.le 2
  simp only [witness,keep,shade_zero S J b,shade_zero S J w,mul_zero,zero_mul]

end Coarse
end Marks

end PD3
