module

public import PD3.PhysicalInitial

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
variable {f g h : ℕ → ℝ}

/-- Domination by some negative power of the physical side length. -/
def PowerDecay (f : ℕ → ℝ) :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, |f n| ^ k * sideR n ≤ 1

theorem Rapid.power (u : Rapid f) : PowerDecay f :=
  ⟨1,by decide,by simpa using u 1⟩

namespace PowerDecay

theorem limit (u : PowerDecay f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨k,p,b⟩ := u
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [b,sideR_top.eventually (eventually_gt_atTop (1 / ε ^ k))] with n hn d
  rw [Real.dist_eq,sub_zero]
  by_contra! h
  have a := (div_lt_iff₀' (by positivity : 0 < ε^k)).mp d
  exact (not_le.mpr a) ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e.le h k)
    (sideR_pos n).le).trans hn)

theorem mono (u : PowerDecay f) (v : ∀ᶠ n in atTop, |g n| ≤ f n) : PowerDecay g := by
  obtain ⟨k,p,b⟩ := u
  refine ⟨k,p,?_⟩
  filter_upwards [b,v] with n hn z
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (z.trans (le_abs_self _)) _) (sideR_pos n).le).trans hn

theorem below (u : PowerDecay f) : ∃ k : ℕ, 0 < k ∧
    ∀ k' ≥ k, ∀ᶠ n in atTop, |f n| ^ k' * sideR n ≤ 1 := by
  have z := u.limit.abs
  rw [abs_zero] at z
  obtain ⟨k,p,b⟩ := u
  refine ⟨k,p,fun i hi => ?_⟩
  filter_upwards [b,z.eventually (ge_mem_nhds zero_lt_one)] with n hn y
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg _) y hi)
    (sideR_pos n).le).trans hn

theorem prod (u : PowerDecay f) (v : Polylog g) : PowerDecay (fun n => g n * f n) := by
  obtain ⟨k,p,b⟩ := u
  refine ⟨k*2,by positivity,?_⟩
  filter_upwards [b,(v.pow (k*2)).lt_side] with n hn y
  rw [abs_mul,mul_pow,pow_mul |f n|,← abs_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right y.le (sq_nonneg _))
    (sideR_pos n).le).trans ?_
  rw [mul_comm (sideR n),mul_assoc,← _root_.sq,← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) (sideR_pos n).le) hn

end PowerDecay

end Gap.Wind

end PD3
