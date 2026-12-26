module

public import PD3.TraceDifference

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {c : Wiring S G} {p : G → Law Bool} {π : Equiv.Perm S} {P Q : Finset S} {z : S}
namespace Damped

variable {A : Finset S} {r : ℝ}


theorem green_work (h : Grounded c p P) (y : S) :
    dissipation c p (fun z => entry c p P z y) = 2 * entry c p P y y := by
  rw [dissipation_eq]
  have e (z) : entry c p P z y *
      (entry c p P z y - transition c p (fun t => entry c p P t y) z) =
      entry c p P z y * ind (z = y) := by
    by_cases a : z ∈ P
    · simp [entry,green_zero h _ a]
    exact congrArg (entry c p P z y * ·) (green_interior h (fun t => ind (t = y)) a)
  simp [e,ind]

theorem delay_gradient (h : Grounded c p P) (a : 0 ≤ r) (A : Finset S) (x y : S) :
    (delay c p P A r y x - delay c p P A r x x)^2 ≤
      (∑ z ∈ A, (entry c p P y z - entry c p P x z)^2) *
      (r^2 * (∑ z ∈ A, kernel c p P A r z x ^ 2)) := by
  rw [delay,delay,resolvent h a,resolvent h a,← mul_sub,← sum_sub_distrib,mul_pow,
    mul_left_comm _ (r^2)]
  simp only [← sub_mul]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq ..) (sq_nonneg _)

theorem delay_work (h : Grounded c p P) (a : 0 ≤ r) {M : ℝ}
    (m : ∀ x, (∑ z ∈ A, kernel c p P A r z x ^ 2) ≤ M) :
    freshEnergy c p (fun x y => delay c p P A r y x - delay c p P A r x x) ≤
      (2 * ∑ z ∈ A, entry c p P z z) * (r^2 * M) := by
  let F := fun z x w => (entry c p P (c.perm w x) z - entry c p P x z)^2
  have e : (∑ x, (joint p).E fun w => ∑ z ∈ A, F z x w) =
      2 * ∑ z ∈ A, entry c p P z z := by
    simp only [Law.sum]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun z _ => green_work h z
  rw [← e,sum_mul]
  apply sum_le_sum
  intro x _
  rw [← Law.mul_const]
  apply (joint p).mono
  intro w
  exact (delay_gradient h a A x (c.perm w x)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (m x) (sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _))

/-- Long-time part of the current trace. If r=L⁻², M=O(L) and
the phase-zero diagonal sum is O(L³), the coefficient is bounded. -/
theorem long_trace (h : Grounded c p P) (a : 0 ≤ r) {M : ℝ}
    (m : ∀ x, (∑ z ∈ A, kernel c p P A r z x ^ 2) ≤ M) (g : S → S → ℝ) :
    (traceFlow c p P g - traceWith c p g (kernel c p P A r))^2 ≤
      energy c p P g * ((2 * ∑ z ∈ A, entry c p P z z) * (r^2 * M)) := by
  have e : traceFlow c p P g - traceWith c p g (kernel c p P A r) =
      traceWith c p g (delay c p P A r) := by
    simp only [traceFlow,traceWith,delay,mul_sub,sum_sub_distrib,Law.sub]
  rw [e]
  exact (centered_delay h a A g).trans
    (mul_le_mul_of_nonneg_left (delay_work h a m)
      (sum_nonneg fun _ _ => (joint p).nonneg_E fun _ => sq_nonneg _))

end Damped


end Current

end PD3
