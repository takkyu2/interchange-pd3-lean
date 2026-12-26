module

public import PD3.OrderSize

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Splice Two Ewens
namespace Marks
open Equiv.Perm
variable {I : Type} [Fintype I] {i j : I} {S A : Finset I} {σ : Equiv.Perm I}
variable {C R : ℝ} {w : ℕ → ℝ} {a b : I → ℝ} {W : Finset I → ℕ → ℝ}

def truncateAt (C x : ℝ) := max (min x C) (-C)

theorem truncate_id {x : ℝ} (h : |x| ≤ C) : truncateAt C x = x := by
  rw [truncateAt,min_eq_left (abs_le.mp h).2,max_eq_left (abs_le.mp h).1]

theorem truncate_unit (h : 0 ≤ C) (x : ℝ) : |truncateAt C x| ≤ C := by
  rw [abs_le]
  exact ⟨le_max_right ..,max_le (min_le_right ..) (by linarith)⟩

theorem truncate_lip (C x y : ℝ) : |truncateAt C x - truncateAt C y| ≤ |x-y| := by
  exact (abs_max_sub_max_le_abs ..).trans
    ((abs_min_sub_min_le_max ..).trans (by simp [abs_nonneg]))

omit [Fintype I] in
theorem kernel_unit (σ : Equiv.Perm I) (i j : I) : |kernel σ i j| ≤ 1 := by
  rw [kernel,abs_of_nonneg (ind_mem _).1]; exact (ind_mem _).2

theorem bounded_pair {g : I → I → ℝ}
    (S : Finset I) (h : 0 ≤ R) (u : ∀ i j, |g i j| ≤ R) :
    |∑ i ∈ S, ∑ j ∈ S, g i j| ≤ (Fintype.card I:ℝ)^2 * R := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => u i j)).trans ?_)
  simp only [sum_const,nsmul_eq_mul,← mul_assoc,← pow_two]
  gcongr
  exact card_le_univ _

theorem moment_bd (S : Finset I) (σ : Equiv.Perm I) (q : ∀ k, |w k| ≤ 1)
    (h : ∀ i, |a i| ≤ C) :
    |moment S w σ a| ≤ (Fintype.card I:ℝ)^2 * C^2 := by
  refine bounded_pair S (by positivity) fun i j => ?_
  simp only [abs_mul,pow_two]
  refine (mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (abs_nonneg _)
    (q _)).trans (kernel_unit ..))).trans ?_
  exact mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))

theorem moment_change (S : Finset I) (σ : Equiv.Perm I) (q : ∀ k, |w k| ≤ 1)
    (p : 0 ≤ C) (t : 0 ≤ R) (h : ∀ i, |a i| ≤ C) (g : ∀ i, |b i| ≤ C)
    (d : ∀ i, |a i-b i| ≤ R) :
    |moment S w σ a - moment S w σ b| ≤
      (Fintype.card I:ℝ)^2 * (2*C*R) := by
  simp only [moment,← sum_sub_distrib,← mul_sub]
  refine bounded_pair S (by positivity) fun i j => ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _)
    (q _)).trans (kernel_unit ..))).trans ?_
  rw [show a i*a j-b i*b j = (a i-b i)*a j + b i*(a j-b j) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (d i) (h j) (abs_nonneg _) t)
    (mul_le_mul (g i) (d j) (abs_nonneg _) p)).trans_eq (by ring)

def gridPay (W : Finset I → ℕ → ℝ) : Payoff I :=
  fun S σ _ y => moment S (W S) σ y

def blockPay (W : Finset I → ℕ → ℝ) (C : ℝ) : Payoff I :=
  fun S σ _ y => moment S (W S) σ (truncateAt C ∘ y)

theorem bounded_block (h : ∀ S k, |W S k| ≤ 1) (p : 0 ≤ C) :
    BoundedTest (blockPay W C) ((Fintype.card I:ℝ)^2 * C^2) :=
  fun S σ _ _ => moment_bd S σ (h _) fun _ => truncate_unit p _

theorem regular_block (h : ∀ S k, |W S k| ≤ 1) (p : 0 ≤ C) :
    Regular (blockPay W C) ((Fintype.card I:ℝ)^2 * (2*C)) := by
  intro S σ a b c d u v hp hq _ z
  refine (moment_change S σ (h _) p hq (a := truncateAt C ∘ b) (b := truncateAt C ∘ d)
    (fun _ => truncate_unit p _) (fun _ => truncate_unit p _)
    (fun i => (truncate_lip ..).trans (z i))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) (by positivity)

theorem remove_block (h : ∀ S k, |W S k| ≤ 1) (p : 0 < C) (q : 0 ≤ R)
    (d : ∀ i, a i ^ 2 ≤ R) (S : Finset I) (σ : Equiv.Perm I) (b : I → ℝ) :
    |gridPay W S σ b a - blockPay W C S σ b a| ≤
      (2*(Fintype.card I:ℝ)^2 / C^2) * R^2 := by
  have u (i) : |a i| ≤ Real.sqrt R :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact d i)
  by_cases z : Real.sqrt R ≤ C
  · have e : truncateAt C ∘ a = a := funext fun i => truncate_id ((u i).trans z)
    rw [gridPay,blockPay,e,sub_self,abs_zero]
    positivity
  have t : C^2 ≤ R := by
    have k := pow_le_pow_left₀ p.le (not_le.mp z).le 2
    rwa [Real.sq_sqrt q] at k
  refine (abs_sub ..).trans ((add_le_add (moment_bd S σ (h _) u)
    (bounded_block h p.le S σ b a)).trans ?_)
  rw [Real.sq_sqrt q]
  calc
    _ ≤ (Fintype.card I:ℝ)^2 * R + (Fintype.card I:ℝ)^2 * R := by gcongr
    _ = 2 * (Fintype.card I:ℝ)^2 * R := by ring
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left t (by positivity :
        0 ≤ 2 * (Fintype.card I:ℝ)^2 * R)).trans_eq (by ring)

end Marks

end PD3
