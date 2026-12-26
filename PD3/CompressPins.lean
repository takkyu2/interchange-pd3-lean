module

public import PD3.SelectEnergy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current
variable {S : Type} [DecidableEq S] [Fintype S]
  {π : Equiv.Perm S} {P Q U : Finset S} {x : S} (f : S → ℝ)

def retained (π : Equiv.Perm S) (Q : Finset S) (f : S → ℝ) (x : S) :=
  if x ∈ Q then tailFlow π Q f x else 0

def shiftAt (π : Equiv.Perm S) (Q : Finset S) (f : S → ℝ) (x : S) :=
  if x ∈ Q then 0 else tailFlow π Q f x

omit [Fintype S] in
theorem retained_eq (h : Live π Q x) :
    retained π Q f x = f x + shiftAt π Q f (π x) - shiftAt π Q f x := by
  by_cases b : π x ∈ Q
  · simp only [retained,shiftAt,tail_pin b,ite_eq_left b]
    split <;> ring
  simp only [retained,shiftAt,tail_next h b,ite_eq_right b]
  split <;> ring

omit [Fintype S] in
theorem compress_tail {x : S} (a : P ⊆ Q) (h : Live π P x) :
    tailFlow π P (retained π Q f) x = tailFlow π P f x - shiftAt π Q f x := by
  have z : Live π Q x := ⟨_,a h.mem⟩
  by_cases b : π x ∈ P
  · rw [tail_pin b,tail_pin b,retained_eq f z,
      show shiftAt π Q f (π x) = 0 from ite_eq_left (a b),add_zero]
  rw [tail_next h b,tail_next h b f,compress_tail a ((live_forward b).mpr h),retained_eq f z]
  ring
termination_by lag π P x
decreasing_by rw [lag_succ h b]; omega

theorem compress_cycle (h : Cycle π U) (b : ¬U ⊆ dead π Q) :
    ∑ y ∈ U, f y = ∑ y ∈ U, retained π Q f y := by
  have z (y) (v : y ∈ U) : Live π Q y := by
    by_contra k
    exact b (h.le_of_mem (closed_dead _ _) v (mem_dead.mpr k))
  rw [sum_congr rfl (fun y v => retained_eq f (z y v)),sum_sub_distrib,sum_add_distrib,
    h.1.sum,add_sub_cancel_right]

omit [Fintype S] in
theorem retained_cauchy {a : ℝ} (π : Equiv.Perm S)
    (b : ((U ∩ Q).card:ℝ) ≤ a) :
    (∑ y ∈ U, retained π Q f y)^2 ≤ a * ∑ y ∈ U, (retained π Q f y)^2 := by
  have u := sum_mul_sq_le_sq_mul_sq U (fun y => ind (y ∈ Q)) (retained π Q f)
  have i (y) : ind (y ∈ Q) * retained π Q f y = retained π Q f y := by
    by_cases h : y ∈ Q <;> simp [retained,ind,h]
  have j (y) : ind (y ∈ Q) ^ 2 = if y ∈ Q then (1:ℝ) else 0 := by
    by_cases h : y ∈ Q <;> simp [ind,h]
  simp only [i,j,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one] at u
  exact u.trans (mul_le_mul_of_nonneg_right b (sum_nonneg (fun _ _ => sq_nonneg _)))

end Current

end PD3
