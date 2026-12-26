module

public import PD3.TailLog

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Gap.Wind TailEstimate
variable {s : ℝ} {n : ℕ}

/-- Unclipped, including the zero padding beyond the last cycle. -/
def prefixEnergy (s : ℝ) (n K : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range K, terminal s n ω i 0 ^ 2

theorem prefixEnergy_bounds (s : ℝ) (n K : ℕ) (ω : Ω) :
    prefixEnergy s n K ω ∈ Set.Icc 0 (Phi s n ω) :=
  ⟨sum_nonneg fun _ _ => sq_nonneg _,sub_nonneg.mp (windTail_bounds ..).1⟩

theorem prefixEnergy_moments (hs : 0 < s) (n K k : ℕ) :
    Integrable (fun ω => prefixEnergy s n K ω ^ k) (law 3 s) := by
  have m : Measurable (prefixEnergy s n K) := Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply 0).comp (terminal_meas s n i)).pow_const 2
  refine (Phi_moments hs n k).mono' (m.pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  obtain ⟨a,b⟩ := prefixEnergy_bounds s n K ω
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg a _)]
  exact pow_le_pow_left₀ a b _

theorem pow_gap {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) (e : ℕ) :
    y^(e+1)-x^(e+1) ≤ ((e:ℝ)+1)*((y-x)*y^e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have c := mul_le_mul_of_nonneg_right ih (a.trans b)
    have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b (e+1)) (sub_nonneg.mpr b)
    push_cast
    rw [pow_succ y (e+1),pow_succ x (e+1)]
    simp only [pow_succ] at c d ⊢
    linarith only [c,d]

theorem prefix_compare (hs : 0 < s) (n K e : ℕ) :
    (∫ ω, Phi s n ω ^ (e+1) ∂law 3 s) - (∫ ω, prefixEnergy s n K ω ^ (e+1) ∂law 3 s)
    ∈ Set.Icc 0 (((e:ℝ)+1) * (∫ ω, windTail s n K ω * Phi s n ω ^ e ∂law 3 s)) := by
  have x : Integrable (windTail s n K) (law 3 s) := by
    simpa only [pow_one] using windTail_moments hs n K 1
  have y := product_int hs x (fun ω => (windTail_bounds ..).1) (fun ω => (windTail_bounds s n K ω).2) e
  have u := Phi_moments hs n (e+1)
  have w := prefixEnergy_moments hs n K (e+1)
  rw [← integral_sub u w,← integral_const_mul]
  refine ⟨integral_nonneg fun ω => sub_nonneg.mpr ?_,integral_mono (u.sub w) (y.const_mul _) ?_⟩
  · exact pow_le_pow_left₀ (prefixEnergy_bounds ..).1 (prefixEnergy_bounds ..).2 _
  exact fun ω => pow_gap (prefixEnergy_bounds s n K ω).1 (prefixEnergy_bounds s n K ω).2 e

/-- This also controls products of the tail and the energy of *all* ranks. -/
theorem rank_mixed_log :
    ∀ᶠ s : ℝ in atTop, ∀ e r : ℕ, ∃ ℓ : ℕ, ∀ K : ℕ → ℕ,
      (∀ᶠ n in atTop, logSide n^ℓ ≤ K n + 1) →
      Tendsto (fun n => logSide n^r *
        ∫ ω, windTail s n (K n) ω * Phi s n ω ^ e ∂law 3 s) atTop (𝓝 0) := by
  filter_upwards [mixed_cut_log,eventually_gt_atTop 0] with s v hs
  intro e r
  obtain ⟨ℓ,z,t,b⟩ := v e r
  refine ⟨ℓ,fun K m => squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (pow_nonneg (logSide_nn n) r) (integral_nonneg fun ω =>
      mul_nonneg (windTail_bounds ..).1 (pow_nonneg (Phi_nonneg ..) _))) ?_ t⟩
  filter_upwards [b,m] with n hn y
  have u : (volumeN n / (K n+1) : ℕ) * logSide n ^ ℓ ≤ V n :=
    (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _)).trans
      (by unfold V; exact_mod_cast Nat.div_mul_le_self (volumeN n) (K n+1))
  have x : Integrable (windTail s n (K n)) (law 3 s) := by
    simpa only [pow_one] using windTail_moments hs n (K n) 1
  refine hn _ u _ (product_int hs x (fun ω => (windTail_bounds ..).1)
    (fun ω => (windTail_bounds s n _ ω).2) e) (fun ω =>
      mul_nonneg (windTail_bounds ..).1 (pow_nonneg (Phi_nonneg ..) _)) ?_
  exact fun ω => mul_le_mul_of_nonneg_right (windTail_short ..) (pow_nonneg (Phi_nonneg ..) _)

theorem prefix_log :
    ∀ᶠ s : ℝ in atTop, ∀ e r : ℕ, ∃ ℓ : ℕ, ∀ K : ℕ → ℕ,
      (∀ᶠ n in atTop, logSide n^ℓ ≤ K n + 1) →
      Tendsto (fun n => logSide n^r * ((∫ ω, Phi s n ω ^ (e+1) ∂law 3 s) -
        ∫ ω, prefixEnergy s n (K n) ω ^ (e+1) ∂law 3 s)) atTop (𝓝 0) := by
  filter_upwards [rank_mixed_log,eventually_gt_atTop 0] with s v hs
  intro e r
  obtain ⟨ℓ,b⟩ := v e r
  refine ⟨ℓ,fun K h => ?_⟩
  have t := (b K h).const_mul ((e:ℝ)+1)
  rw [mul_zero] at t
  refine squeeze_zero (fun n => mul_nonneg (pow_nonneg (logSide_nn n) r)
    (prefix_compare hs n (K n) e).1) (fun n => ?_) t
  rw [mul_left_comm ((e:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left (prefix_compare hs n (K n) e).2 (pow_nonneg (logSide_nn n) r)

end PD3
