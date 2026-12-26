module

public import PD3.WeightedCharge

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Two Splice Pulse
namespace MarkedCurrent

variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
  {μ : Law (Equiv.Perm X)} {r : ℕ} {ε : ℝ} {x y : X}

omit [DecidableEq X] in
theorem pop_bounds (π : Equiv.Perm X) {t : ℕ} (u : t ≤ r) :
    0 ≤ population π r ∧ population π r ≤ population π t ∧ population π t ≤ 1 := by
  refine ⟨(uniform X).nonneg_E fun _ => (ind_mem _).1,
    (uniform X).mono fun x => ind_mono fun h i hi => h i (hi.trans_le u),?_⟩
  refine le_trans ((uniform X).mono (g := fun _ => 1) fun _ => (ind_mem _).2) ?_
  exact (Law.const ..).le

omit [DecidableEq X] in
theorem net_diff (π : Equiv.Perm X) (f : X → ℝ) (b : ∀ x, |f x| ≤ 1)
    {t : ℕ} (u : t ≤ r) :
    |net π f t - net π f r| ≤ population π t - population π r := by
  unfold net population
  rw [← Law.sub,← Law.sub,abs_le]
  constructor
  · rw [← Law.neg]
    apply Law.mono
    intro x
    have z : 0 ≤ ind (Long π x t) - ind (Long π x r) :=
      sub_nonneg.mpr (ind_mono fun h i hi => h i (hi.trans_le u))
    rw [← sub_mul]
    simpa using mul_le_mul_of_nonneg_left (abs_le.mp (b x)).1 z
  apply Law.mono
  intro x
  rw [← sub_mul]
  exact mul_le_of_le_one_right
    (sub_nonneg.mpr (ind_mono fun h i hi => h i (hi.trans_le u))) (abs_le.mp (b x)).2

omit [DecidableEq X] in
theorem net_bound (π : Equiv.Perm X) (f : X → ℝ) (b : ∀ x, |f x| ≤ 1) (r : ℕ) :
    net π f r ^ 2 ≤ 1 := by
  have a : |net π f r| ≤ 1 := by
    unfold net
    rw [abs_le]
    have y (x) : |ind (Long π x r)*f x| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (ind_mem _).1]
      exact (mul_le_of_le_one_right (ind_mem _).1 (b x)).trans (ind_mem _).2
    constructor
    · exact (Law.const ..).symm.le.trans ((uniform X).mono fun x => (abs_le.mp (y x)).1)
    exact ((uniform X).mono fun x => (abs_le.mp (y x)).2).trans_eq (Law.const ..)
  simpa using pow_le_pow_left₀ (abs_nonneg _) a 2

omit [DecidableEq X] in
theorem residual_estimate (π : Equiv.Perm X) (f : X → X → ℝ) (b : ∀ x y, |f x y| ≤ 1)
    {t : ℕ} (u : t ≤ r) (h : net π (fun x => f x (π x)) t = 0) :
    2*quadratic π (fun x => f x (π x)) ≤
      residual f r π + 3*(population π t - population π (2*r)) := by
  have a := net_diff π (fun x => f x (π x)) (fun _ => b ..) u
  rw [h,zero_sub,abs_neg] at a
  have v := pop_bounds π u
  have w := pop_bounds π (show r ≤ 2*r by omega)
  have y : |net π (fun x => f x (π x)) r| ≤ 1 :=
    a.trans ((sub_le_self _ v.1).trans v.2.2)
  have g := (mul_le_of_le_one_right (abs_nonneg _) y).trans a
  rw [← pow_two,sq_abs] at g
  unfold residual
  linarith only [g,mul_le_mul_of_nonneg_left
    (show population π r + population π (2*r) ≤ 2 by linarith [w]) (sub_nonneg.mpr w.2.1),
    v.2.1,w.2.1]

omit [DecidableEq X] in
theorem residual_floor (π : Equiv.Perm X) (f : X → X → ℝ) (b : ∀ x y, |f x y| ≤ 1)
    (r : ℕ) : -4 ≤ residual f r π := by
  have v := pop_bounds π (le_refl r)
  have p : |quadratic π (fun x => f x (π x))| ≤ 1 := by
    apply avg_abs
    intro x y
    rw [abs_mul,abs_of_nonneg (ind_mem _).1,abs_mul]
    refine (mul_le_of_le_one_right (ind_mem _).1 ?_).trans (ind_mem _).2
    exact (mul_le_of_le_one_right (abs_nonneg _) (b ..)).trans (b ..)
  unfold residual
  linarith only [(abs_le.mp p).1,net_bound π (fun x => f x (π x)) (fun _ => b ..) r,
    pow_le_pow_left₀ v.1 v.2.2 2,sq_nonneg (population π (2*r))]

end MarkedCurrent

end PD3
