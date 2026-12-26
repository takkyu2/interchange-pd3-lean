module

public import PD3.Shift

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
namespace PD3

/-- The power sums are easier to integrate before sorting. -/
def powerMass (k : ℕ) (u : Sticks) : ℝ := ∑' j, piece u j ^ k

theorem unit_integrable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hm : Measurable f) (h : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable <| Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h y).1]; exact (h y).2

theorem bounded_pow {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    x^k ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩

theorem bounded_mul {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x*y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

theorem bounded_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1-x ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

theorem power_meas (k : ℕ) : Measurable (powerMass k) :=
  Measurable.tsum (f := fun j u => piece u j ^ k)
    (fun j => (measurable_piece j).pow_const _)

theorem power_small (u : Sticks) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    piece u j^k ≤ piece u j :=
  pow_le_of_le_one (piece_nonneg ..) (piece_le ..) hk.ne'

theorem power_sum (u : Sticks) {k : ℕ} (hk : 0 < k) :
    Summable fun j => piece u j ^ k :=
  Summable.of_nonneg_of_le (fun _ => pow_nonneg (piece_nonneg ..) _)
    (power_small u hk) (stick_summable u)

theorem power_unit {k : ℕ} (hk : 0 < k) (u : Sticks) : powerMass k u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨tsum_nonneg (fun _ => pow_nonneg (piece_nonneg ..) _),
    ((power_sum u hk).tsum_le_tsum (power_small u hk) (stick_summable u)).trans (stick_le u)⟩

theorem power_integrable {k : ℕ} (hk : 0 < k) :
    Integrable (powerMass k) sticks := unit_integrable (power_meas _) (power_unit hk)

theorem pd_power (u : Sticks) {k : ℕ} (hk : 0 < k) :
    HasSum (fun i => pd u i ^ k) (powerMass k u) :=
  (descending_hasSum (stick_summable u) (piece_nonneg u) (· ^ k)
    (zero_pow hk.ne') _).mpr (power_sum u hk).hasSum

theorem power_rec {k : ℕ} (hk : 0 < k) (u : Sticks) :
    powerMass k u = (u 0:ℝ)^k + (1 - (u 0:ℝ))^k * powerMass k (rest u) := by
  unfold powerMass
  rw [(power_sum u hk).tsum_eq_zero_add,piece_first]
  simp_rw [piece_rest,mul_pow,tsum_mul_left]

theorem head_pow_integrable (k : ℕ) : Integrable (fun u : Sticks => (u 0:ℝ)^k) sticks :=
  unit_integrable (by fun_prop) (fun u => bounded_pow (u 0).property _)

theorem head_pow (k : ℕ) : (∫ u, (u 0:ℝ) ^ k ∂sticks) = 1 / ((k:ℝ)+1) :=
  (head_expect (fun t => (t:ℝ)^k) (by fun_prop)).trans (uniform_pow k)

theorem power_mean {k : ℕ} (hk : 0 < k) :
    (∫ u, powerMass k u ∂sticks) = 1 / (k:ℝ) := by
  let y := ∫ u, powerMass k u ∂sticks
  have eq : y = 1 / ((k:ℝ)+1) + 1 / ((k:ℝ)+1) * y := by
    calc
      _ = ∫ u, (u 0:ℝ)^k + (1 - (u 0:ℝ))^k * powerMass k (rest u) ∂sticks :=
        integral_congr_ae (Eventually.of_forall fun u => power_rec hk u)
      _ = _ := by
        have b : Integrable (fun u => (1-(u 0:ℝ))^k * powerMass k (rest u)) sticks :=
          unit_integrable ((show Measurable (fun u : Sticks => (1-(u 0:ℝ))^k)
            by fun_prop).mul ((power_meas k).comp measurable_rest))
            (fun u => bounded_mul (bounded_pow (bounded_one_sub (u 0).property) _) (power_unit hk _))
        rw [integral_add (head_pow_integrable _) b,head_pow,
          split_expect (fun t => (1-(t:ℝ))^k) (powerMass k) (by fun_prop) (power_meas _),
          uniform_residual_pow]
  change y = _
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  field_simp at eq ⊢
  linarith only [eq]

theorem piece_mass : ∀ᵐ u ∂sticks, HasSum (piece u) 1 := by
  have a : (∫ u, powerMass 1 u ∂sticks) = 1 := by
    simpa using power_mean (k := 1) (by decide)
  have h : (fun u => 1 - powerMass 1 u) =ᵐ[sticks] (fun _ => (0:ℝ)) := by
    apply (integral_eq_zero_iff_of_nonneg
      (show 0 ≤ (fun u => 1 - powerMass 1 u) from fun u =>
        sub_nonneg.mpr (power_unit (by decide) u).2)
      ((integrable_const _).sub (power_integrable (by decide)))).mp
    rw [integral_sub (integrable_const _) (power_integrable (by decide)),a]
    simp
  filter_upwards [h] with u hu
  have e : ∑' i, piece u i = 1 := by
    simpa [powerMass] using (sub_eq_zero.mp hu).symm
  exact (stick_summable u).hasSum_iff.mpr e

theorem pd_mass : ∀ᵐ u ∂sticks, HasSum (pd u) 1 := by
  filter_upwards [piece_mass] with u hu using (pd_sum_iff u 1).mpr hu

end PD3
