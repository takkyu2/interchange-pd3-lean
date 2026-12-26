module

public import PD3.GridTransfer

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind
variable {k j q n : ℕ} {t u v d a b η H L x y : ℝ} {P : ℝ → Prop}

/-- Coefficients of the cumulative law against its total and its first moment. -/
def massTerm (t : ℝ) := 4*t-3*t^2
def firstTerm (t : ℝ) := 6*(t^2-t)

def residual (q : ℕ) (d t k : ℝ) (i : ℕ) :=
  d*(ind (i+1 ≤ q) - massTerm t - firstTerm t*((i:ℝ)+1)/k) - 8/k

theorem sum_first (m : ℕ) : (∑ i ∈ range m, (i:ℝ)) = m*(m-1:ℝ)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; push_cast; ring

theorem sum_product (m : ℕ) : (∑ i ∈ range m, (i:ℝ)*((i:ℝ)+1)) =
    m*((m:ℝ)^2-1)/3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; push_cast; ring

theorem zero_trick (g : ℕ → ℝ) (h : q ≤ k) :
    (∑ i ∈ range k, ind (i+1 ≤ q) * g i) = ∑ i ∈ range q, g i := by
  have z : (range k).filter (fun i => i+1 ≤ q) = range q := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [← z,sum_filter]
  exact sum_congr rfl fun i _ => by simp only [ind,ite_mul,one_mul,zero_mul]

theorem sum_residual (h : q ≤ k) (d t : ℝ) (hk : 0 < (k:ℝ)) (e : (q:ℝ) = t*k) :
    (∑ i ∈ range k, residual q d t k i) = 3*d*t*(1-t) - 8 := by
  have a := zero_trick (fun _ => 1) h
  simp only [mul_one,sum_const,card_range,nsmul_eq_mul] at a
  simp only [residual,sum_sub_distrib,← mul_sum,← Finset.sum_div,sum_add_distrib,
    a,sum_first,sum_const,card_range,nsmul_eq_mul,e]
  unfold massTerm firstTerm
  field_simp
  ring

theorem moment_residual (h : q ≤ k) (d t : ℝ) (hk : 0 < (k:ℝ)) (e : (q:ℝ) = t*k) :
    (∑ i ∈ range k, residual q d t k i * (i:ℝ)) =
      d*t*(1-t)*(3*k/2-2) - 4*(k-1:ℝ) := by
  have y (i : ℕ) : residual q d t k i * (i:ℝ) =
      d * (ind (i+1 ≤ q) * i - massTerm t * i -
        firstTerm t / k * ((i:ℝ)*(i+1:ℝ))) - 8/k * i := by unfold residual; ring
  simp only [y,sum_sub_distrib,← mul_sum,zero_trick _ h,sum_first,sum_product,e]
  unfold massTerm firstTerm
  field_simp
  ring

theorem residual_sign (h : q ≤ k) (hd : |d| ≤ 1)
    (hk : 2 ≤ k) (t : ℝ) (e : (q:ℝ) = t*k) :
    (∑ i ∈ range k, residual q d t k i * ((k:ℝ)-(i+1:ℝ))) ≤ 0 ∧
    (∑ i ∈ range k, residual q d t k i * (i:ℝ)) ≤ 0 := by
  have p : (2:ℝ) ≤ k := by exact_mod_cast hk
  have b : 0 < (k:ℝ) := by linarith
  have f : 0 ≤ t := nonneg_of_mul_nonneg_left (e ▸ Nat.cast_nonneg q) b
  have g : t ≤ 1 := (mul_le_mul_iff_of_pos_right b).mp (by
    rw [← e,one_mul]; exact_mod_cast h)
  have z : d*t ≤ 1 := (mul_le_of_le_one_left f ((le_abs_self _).trans hd)).trans g
  have l : d*t*(1-t) ≤ 1 :=
    (mul_le_of_le_one_left (by linarith) z).trans (by linarith)
  have u := sum_residual h d t b e
  have v := moment_residual h d t b e
  constructor
  · have w (i : ℕ) : (k:ℝ)-(i+1:ℝ) = ((k:ℝ)-1)-i := by ring
    simp only [w,mul_sub,sum_sub_distrib,← sum_mul,u,v]
    linarith only [mul_le_mul_of_nonneg_right l
      (by linarith : 0 ≤ 3*(k:ℝ)/2-1),p]
  rw [v]
  linarith only [mul_le_mul_of_nonneg_right l
    (by linarith : 0 ≤ 3*(k:ℝ)/2-2),p]

def gridCut (v : ℝ) (k : ℕ) := ⌊v*k⌋₊
def snappedCut (v : ℝ) (k : ℕ) := (gridCut v k:ℝ) / k

def stepWeight (H d v : ℝ) (k j : ℕ) :=
  if 2 ≤ k ∧ j ≤ k then
    (d * (ind (j ≤ gridCut v k) - massTerm (snappedCut v k) -
      firstTerm (snappedCut v k)*((j:ℝ)/k)) - 8/k) / H else 0

theorem cut_le (h : v ∈ Set.Icc (0:ℝ) 1) (k : ℕ) : gridCut v k ≤ k := by
  have a : v*k ≤ (k:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) h.2
  exact Nat.floor_le_of_le a

theorem step_eq (a : 2 ≤ k) (b : j ∈ range k) :
    stepWeight H d v k (j+1) =
      residual (gridCut v k) d (snappedCut v k) k j / H := by
  rw [stepWeight,ite_eq_left ⟨a,mem_range.mp b⟩,residual,Nat.cast_add,Nat.cast_one,
    mul_div_assoc]

theorem step_negative (h : v ∈ Set.Icc (0:ℝ) 1) (hd : |d| ≤ 1)
    (p : 0 < H) : GridNegative (stepWeight H d v) := by
  refine ⟨by intro j; simp [stepWeight],?_⟩
  intro k a
  have b : (1:ℝ) < k := by exact_mod_cast a
  have z : 0 < (k:ℝ) := by linarith
  have e : (gridCut v k:ℝ) = snappedCut v k*k := (div_mul_cancel₀ _ z.ne').symm
  have m := residual_sign (cut_le h k) hd a _ e
  have q : 0 < H*((k:ℝ)*(k-1:ℝ)) := by have := sub_pos.mpr b; positivity
  unfold mixZ mixT
  constructor
  · refine le_trans (le_of_eq ?_) (div_nonpos_of_nonpos_of_nonneg m.1 q.le)
    rw [Finset.sum_div]
    exact sum_congr rfl fun i hi => by rw [step_eq a hi,div_mul_div_comm]
  refine le_trans (le_of_eq ?_) (div_nonpos_of_nonpos_of_nonneg m.2 q.le)
  rw [Finset.sum_div]
  exact sum_congr rfl fun i hi => by rw [step_eq a hi,div_mul_div_comm]

end Marks

end PD3
