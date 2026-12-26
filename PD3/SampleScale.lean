module

public import PD3.BatchNoise

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse
variable {s : ℝ} {n r m : ℕ} {ω : Ω} {I : Type} [Fintype I] [DecidableEq I]
  {f g : ℕ → ℝ}

theorem cutAt_slow (h : Polylog f) :
    Polylog (fun n => cutAt n (f n)) :=
  (slow_const 1).add (slow_log.mul h).abs

theorem noise_nn (m : ℕ) : 0 ≤ noise m := Real.sqrt_nonneg _

theorem noise_ge (m : ℕ) : 1/(m:ℝ) ≤ noise m := by
  rcases m with _|m
  · simp [noise]
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr (by simp))

theorem noise_cut {x : ℝ} (b : 0 < logSide n) (c : cutAt n x ^ 4 ≤ m) :
    |x * noise m| ≤ 1 / logSide n := by
  have t := cutAt_pos n x
  rw [abs_mul,abs_of_nonneg (noise_nn _)]
  refine le_trans ?_ (cutAt_price (x := x) b)
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [inv_pow,← pow_mul,← one_div]
  exact one_div_le_one_div_of_le (by positivity) c

theorem choose_batch (h : Polylog f) :
    ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧ Polylog (fun n => (m n:ℝ)) ∧
      Tendsto (fun n => f n * noise (m n)) atTop (𝓝 0) := by
  refine ⟨fun n => ⌈cutAt n (f n) ^ 4⌉₊,fun n =>
    Nat.ceil_pos.mpr (pow_pos (cutAt_pos ..) _),?_,?_⟩
  · refine (((cutAt_slow h).pow 4).add (slow_const 1)).mono ?_
    filter_upwards with n
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (logSide_top.const_div_atTop 1)
  filter_upwards [logSide_top.eventually (eventually_gt_atTop 0)] with n e
  rw [Real.norm_eq_abs]
  exact noise_cut e (Nat.le_ceil _)

theorem choose_width (h : Polylog f) :
    ∃ D : ℕ → ℝ, (∀ n, 0 < D n) ∧ Polylog D ∧
      Tendsto (fun n => 1/D n) atTop (𝓝 0) ∧
      Tendsto (fun n => f n * (1/D n)) atTop (𝓝 0) := by
  obtain ⟨m,p,w,u⟩ := choose_batch ((slow_const 1).add h.abs)
  refine ⟨fun n => m n,fun n => Nat.cast_pos.mpr (p n),w,?_,?_⟩
  · refine squeeze_zero (fun _ => by positivity) (fun n => (noise_ge _).trans ?_) u
    exact le_mul_of_one_le_left (noise_nn _) (le_add_of_nonneg_right (abs_nonneg _))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) u
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ 1/(m n:ℝ) by positivity)]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (noise_ge _)
    (by positivity) (by positivity)

theorem choose_short :
    ∀ᶠ s : ℝ in atTop, ∀ u, Polylog u → ∀ k R, admissible k R →
      ∃ (Q : ℕ → ℝ) (M : ℕ → ℕ), Polylog Q ∧
        (∀ᶠ n in atTop, 0 < Q n ∧ R n ≤ M n ∧ V n / Q n < M n + 1) ∧
        Tendsto (fun n => u n * ∫ ω, shortEnergy s n (M n) ω ∂law 3 s) atTop (𝓝 0) := by
  filter_upwards [short_winding_log] with s h
  rintro u ⟨j,z⟩ k R ⟨p,t⟩
  obtain ⟨ℓ,y⟩ := h j
  let Q (n) := logSide n^ℓ
  let M (n) := ⌊V n / Q n⌋₊
  have b : Polylog Q := slow_log.pow ℓ
  have d : ∀ᶠ n in atTop, 0 < Q n :=
    (logSide_top.eventually (eventually_gt_atTop 0)).mono fun n e => pow_pos e _
  have c := (ratio_small p (R := R) (t.mono fun n g =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : R n ≤ 2*R n) k)).trans g.2)).prod b
  refine ⟨Q,M,b,?_,?_⟩
  · filter_upwards [d,c.limit.eventually (ge_mem_nhds zero_lt_one)] with n a e
    refine ⟨a,Nat.le_floor ?_,Nat.lt_floor_add_one _⟩
    rw [← mul_div_assoc,div_le_one (V_pos n),mul_comm] at e
    exact (le_div_iff₀ a).mpr e
  have l := y M (d.mono fun n e => (le_div_iff₀ e).mp
    (Nat.floor_le (div_nonneg (V_pos n).le e.le)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [z] with n hn
  have a : 0 ≤ ∫ ω, shortEnergy s n (M n) ω ∂law 3 s := integral_nonneg (fun _ => short_nn ..)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg a]
  exact mul_le_mul_of_nonneg_right hn.2 a

end Marks

end PD3
