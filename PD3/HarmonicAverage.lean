module

public import PD3.HarmonicWiring

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

namespace Gap.Harmonic

open Toth34 Toth34.Route Toth34.Readers Current

variable {S I : Type} [Fintype S] [DecidableEq I] [Fintype I]
  {C : Wiring S I} {p : I → Law Bool}
  {Y : Type} [Fintype Y] {x : Y → S → Coord} {u : Y → S → ℝ} {w : Fin 3 → S → S → ℝ}
  {c : S → S → ℝ} {r d A : ℝ}

def totalTrial (r d : ℝ) (x : Y → S → Coord) (u : Y → S → ℝ) (i : Fin 3) (z : S) :=
  ∑ y, trial r d (x y) (u y) i z

def centers (x : Y → S → Coord) (z : S) := univ.filter fun y => 0 < rise (x y z)

def Overlap (x : Y → S → Coord) (A : ℝ) := ∀ z, ((centers x z).card:ℝ) ≤ A

omit [Fintype S] in
theorem total_jump (h : Overlap x A) (r d : ℝ) (u : Y → S → ℝ) (i : Fin 3) (z v : S) :
    (totalTrial r d x u i v - totalTrial r d x u i z)^2 ≤
      2*A * ∑ y, (trial r d (x y) (u y) i v - trial r d (x y) (u y) i z)^2 := by
  let U := centers x z ∪ centers x v
  let q := fun y => trial r d (x y) (u y) i v - trial r d (x y) (u y) i z
  have e : ∑ y ∈ U, q y = ∑ y, q y := by
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    have t : rise (x y z) ≤ 0 ∧ rise (x y v) ≤ 0 := by simpa [U,centers] using hy
    simp only [q,trial,spur_zero t.1,spur_zero t.2,sub_self]
  have m : (U.card : ℝ) ≤ 2*A := by
    have a := Nat.cast_le (α := ℝ) |>.mpr (card_union_le (centers x z) (centers x v))
    rw [Nat.cast_add] at a
    unfold U
    linarith only [a,h z,h v]
  unfold totalTrial
  rw [← sum_sub_distrib,← e]
  have t : (∑ y ∈ U, q y)^2 ≤ U.card * ∑ y ∈ U, q y ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) q
  exact t.trans (mul_le_mul m (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans m))

theorem total_work (C : Wiring S I) (p : I → Law Bool) (h : Overlap x A)
    (r d : ℝ) (u : Y → S → ℝ) (i : Fin 3) :
    dissipation C p (totalTrial r d x u i) ≤
      2*A * ∑ y, dissipation C p (trial r d (x y) (u y) i) := by
  unfold dissipation
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← Law.sum,← Law.const_mul]
  exact (joint p).mono fun b => total_jump h r d u i z (C.perm b z)

theorem total_force (C : Wiring S I) (p : I → Law Bool) (w : S → S → ℝ)
    (r d : ℝ) (x : Y → S → Coord) (u : Y → S → ℝ) (i : Fin 3) :
    force C p w (totalTrial r d x u i) =
      ∑ y, force C p w (trial r d (x y) (u y) i) := by
  unfold totalTrial force
  simp_rw [mul_sum]
  exact sum_comm

theorem spread (hr : 1 ≤ r) (hd : 0 ≤ d) (hu : d ≤ 1)
    (f : ∀ y, Fits C p (x y) w c r) (h : ∀ y, Caloric C p (x y) (u y)) :
    (∑ y, loss C p r d (x y) (u y)) + (∑ i, force C p (w i) (totalTrial r d x u i)) ≤
      1001*d * ∑ y, expense C p c (x y) (u y) := by
  simp_rw [total_force]
  rw [sum_comm,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun y _ => box_energy hr hd hu (f y) (h y)

theorem pay_force {M E a : ℝ} (hd : 0 ≤ d) (h : 0 ≤ A) (hm : 0 ≤ M) (he : 0 ≤ E)
    (g : a^2 ≤ M * (2*A * (500000*d^2*E))) : -a ≤ 500*d*(A*M+E) := by
  have t : (-a)^2 ≤ (500*d*(A*M+E))^2 := by
    linarith only [g,sq_nonneg (d*(A*M-E))]
  exact le_of_sq_le_sq t (by positivity)

/-- Combine the translated tests *before* applying the bound on the drift.
Only the overlap of their supports enters the estimate. -/
theorem interior (hr : 1 ≤ r) (hd : 0 ≤ d) (hu : d ≤ 1)
    (f : ∀ y, Fits C p (x y) w c r) (h : ∀ y, Caloric C p (x y) (u y))
    (a : 0 ≤ A) (j : Overlap x A) (M : Fin 3 → ℝ) (hm : ∀ i, 0 ≤ M i)
    (e : ∀ i, force C p (w i) (totalTrial r d x u i)^2 ≤
      M i * dissipation C p (totalTrial r d x u i)) :
    (∑ y, loss C p r d (x y) (u y)) ≤
      d * (500*A * (∑ i, M i) + 2501 * (∑ y, expense C p c (x y) (u y))) := by
  let E := ∑ y, expense C p c (x y) (u y)
  have n : 0 ≤ E := sum_nonneg fun y _ => expense_nn (f y) _
  have l (i : Fin 3) : -force C p (w i) (totalTrial r d x u i) ≤ 500*d*(A*M i+E) := by
    refine pay_force hd a (hm i) n ((e i).trans (mul_le_mul_of_nonneg_left
      ((total_work C p j r d u i).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (hm i)))
    unfold E
    rw [mul_sum]
    exact sum_le_sum fun y _ => trial_energy hr hd hu (f y) _ i
  have m := sum_le_sum (s := univ) (fun i _ => l i)
  rw [sum_neg_distrib,← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at m
  norm_num only [Nat.cast_ofNat] at m
  unfold E at m
  linarith only [m,spread hr hd hu f h]

end Gap.Harmonic

end PD3
