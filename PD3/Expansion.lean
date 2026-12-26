module

public import PD3.StickMoment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

open Nat (factorial)
namespace Ewens

variable {I J : Type} [DecidableEq I] {d : I → ℕ} {A S : Finset I}

def fac (k : ℕ) : ℝ := factorial k

@[simp] theorem fac_zero : fac 0 = 1 := by simp [fac]

theorem fac_pos (k : ℕ) : 0 < fac k := Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem fac_succ (k : ℕ) : fac (k+1) = ((k:ℝ)+1) * fac k := by
  simp [fac,Nat.factorial_succ]

def kernel (a b : ℕ) (t : unitInterval) := (t:ℝ)^a*(1-(t:ℝ))^b

theorem kernel_meas (a b : ℕ) : Measurable (kernel a b) := by unfold kernel; fun_prop

theorem kernel_unit (a b : ℕ) (t : unitInterval) : kernel a b t ∈ Set.Icc (0:ℝ) 1 :=
  bounded_mul (bounded_pow t.property _) (bounded_pow (bounded_one_sub t.property) _)

theorem kernel_int (a b : ℕ) : Integrable (kernel a b) volume :=
  unit_integrable (kernel_meas ..) (kernel_unit a b)

theorem beta (a b : ℕ) :
    (∫ t, kernel a b t) = fac a * fac b / fac (a+b+1) := by
  induction b generalizing a with
  | zero =>
    simp only [kernel,pow_zero,mul_one,uniform_pow,Nat.add_zero,fac_zero,fac_succ]
    have := fac_pos a
    field_simp
  | succ b ih =>
    have e : kernel a (b+1) = fun t => kernel a b t - kernel (a+1) b t := by
      ext t; simp only [kernel,pow_succ]; ring
    rw [e,integral_sub (kernel_int ..) (kernel_int ..),ih a,ih (a+1),
      show a+1+b = a+b+1 by omega,show a+(b+1) = a+b+1 by omega,
      fac_succ (a+b+1),fac_succ a,fac_succ b]
    have := fac_pos (a+b+1)
    push_cast
    field_simp
    ring

def order (d : I → ℕ) (S : Finset I) := ∑ i ∈ S, d i

def moment (d : I → ℕ) (S : Finset I) (u : Sticks) :=
  ∏ i ∈ S, powerMass (d i) u

def scaledMoment (d : I → ℕ) (S : Finset I) :=
  fac (order d S) * ∫ u, moment d S u ∂sticks

omit [DecidableEq I] in
theorem moment_meas (d : I → ℕ) (S : Finset I) : Measurable (moment d S) :=
  Finset.measurable_prod _ fun i _ => power_meas (d i)

omit [DecidableEq I] in
theorem moment_unit (v : ∀ i, 0 < d i) (S : Finset I) (u : Sticks) :
    moment d S u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun i _ => (power_unit (v i) u).1,
    prod_le_one₀ (fun i _ => (power_unit (v i) u).1) fun i _ => (power_unit (v i) u).2⟩

theorem expansion (v : ∀ i, 0 < d i) (S : Finset I) (u : Sticks) :
    moment d S u = ∑ A ∈ S.powerset,
      kernel (order d A) (order d (S \ A)) (u 0) * moment d (S \ A) (rest u) := by
  unfold moment
  simp_rw [fun i => power_rec (v i) u]
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro A _
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,← mul_assoc]
  rfl

theorem split_moment (v : ∀ i, 0 < d i) (S : Finset I) :
    (∫ u, moment d S u ∂sticks) = ∑ A ∈ S.powerset,
      (fac (order d A)*fac (order d (S \ A))/fac (order d S+1)) *
        ∫ u, moment d (S \ A) u ∂sticks := by
  simp_rw [expansion v S]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun A h => ?_
    have e : order d A + order d (S \ A) = order d S :=
      (add_comm ..).trans (sum_sdiff (mem_powerset.mp h))
    rw [split_expect _ _ (kernel_meas ..) (moment_meas ..),beta,e]
  intro A _
  exact unit_integrable (((kernel_meas ..).comp (measurable_pi_apply 0)).mul
    ((moment_meas ..).comp measurable_rest)) (fun u => bounded_mul
      (kernel_unit ..) (moment_unit v _ _))

theorem moment_rec (v : ∀ i, 0 < d i) (S : Finset I) :
    ((order d S:ℝ)+1)*scaledMoment d S =
      ∑ A ∈ S.powerset, fac (order d A) * scaledMoment d (S \ A) := by
  rw [scaledMoment,← mul_assoc,← fac_succ,split_moment v S,mul_sum]
  apply sum_congr rfl
  intro A _
  rw [scaledMoment]
  have := fac_pos (order d S+1)
  field_simp

end Ewens

end PD3
