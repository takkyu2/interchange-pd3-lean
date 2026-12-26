module

public import PD3.ShortActual

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Gap Gap.Wind Pin TraceArc MarkedCurrent
set_option synthInstance.maxSize 512
variable {s c e : ℝ} {n a M i j t : ℕ} {ω : Ω} {x y : Point 3 n}
open Real

def largeLeg (s : ℝ) (n : ℕ) (ω : Ω) := ind (logSide n ^ 2 < peak s n 0 ω)

theorem large_nn (s : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ largeLeg s n ω := (ind_mem _).1

theorem large_int (s : ℝ) (n : ℕ) :
    Integrable (largeLeg s n) (law 3 s) := by
  have h := (integrable_const (μ := law 3 s) (1:ℝ)).indicator
    (measurableSet_lt (measurable_const (a := logSide n ^ 2)) (peak_meas s n 0))
  exact h

theorem rare_leg (hs : 0 < s) : Rapid (fun n => ∫ ω, largeLeg s n ω ∂law 3 s) := by
  have v : Rapid (fun n => exp (-(logSide n ^ 2))) := by
    simpa only [one_mul] using rapid_log_square zero_lt_one
      (Eventually.of_forall (fun n => le_refl (logSide n ^ 2)))
  have b := v.right (mod_volume.mul (mod_const (expBound s)))
  intro k
  filter_upwards [b k] with n hn
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sideR_pos n).le k)) hn
  rw [abs_of_nonneg (integral_nonneg (large_nn s n))]
  refine le_trans ?_ (le_abs_self _)
  obtain ⟨i,p⟩ := peak_exp hs n 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p (exp_pos _).le)
  rw [← integral_const_mul]
  refine integral_mono (large_int s n) (i.const_mul _) fun ω => ?_
  rw [← exp_add,largeLeg,ind]
  split
  · exact one_le_exp_iff.mpr (by linarith)
  exact (exp_pos _).le

theorem readable : ∀ᶠ n in atTop, logSide n ^ 2 ≤ rangeStep n := by
  filter_upwards [((slow_const 3).mul (slow_log.pow 2)).lt_side] with n h
  rw [rangeStep,le_div_iff₀' (by norm_num : (0:ℝ) < 3)]
  exact (le_abs_self _).trans h.le

theorem read_moderate : Moderate readBound := by
  have z : Moderate rangeStep := by
    unfold rangeStep
    simpa only [div_eq_mul_inv] using mod_side.mul (mod_const 3⁻¹)
  exact ((mod_const 4).mul (scales_small.moderate.pow 2)).mul ((z.mul mod_volume).pow 2)

theorem decoded_slow :
    ∀ᶠ s : ℝ in atTop, Polylog (fun n =>
      (spatialLaw s n).E (fun σ => readTotal σ ^ 2)) := by
  filter_upwards [total_moments,eventually_gt_atTop 0] with s u hs
  refine ((u 1).add ((rare_leg hs).prod (read_moderate.pow 2)).small).mono ?_
  filter_upwards [readable] with n d
  rw [abs_of_nonneg (Law.nonneg_E _ (fun _ => sq_nonneg _)),spatial_E,
    ← integral_const_mul,← integral_add (total_int hs n 1) ((large_int s n).const_mul _)]
  refine integral_mono (state_integrable s n (fun σ => readTotal σ ^ 2))
    ((total_int hs n 1).add ((large_int s n).const_mul _)) fun ω => ?_
  rcases le_or_gt (peak s n 0 ω) (logSide n ^ 2) with h|h
  · rw [readTotal_true (h.trans d)]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (large_nn ..))
  rw [largeLeg,ind_true h,mul_one]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀
    (readTotal_bounds _).1 (readTotal_bounds _).2 2)

end Dyadic

namespace Dyadic
open Gap Gap.Wind Pin TraceArc MarkedCurrent
set_option synthInstance.maxSize 512
variable {s c e : ℝ} {n a M i j t : ℕ} {ω : Ω} {x y : Point 3 n}
open Real

def highRemainder (s : ℝ) (n : ℕ) (ω : Ω) :=
  largeLeg s n ω * crest s n ω ^ 2

theorem high_nn (s : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ highRemainder s n ω :=
  mul_nonneg (large_nn ..) (sq_nonneg _)

theorem high_int (hs : 0 < s) (n : ℕ) :
    Integrable (highRemainder s n) (law 3 s) := by
  have i := crest_power_int hs n 1
  refine i.mono' ((large_int s n).aestronglyMeasurable.mul i.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (high_nn ..)]
  exact mul_le_of_le_one_left (sq_nonneg _) (ind_mem _).2

theorem high_decay :
    ∀ᶠ s : ℝ in atTop, PowerDecay (fun n => ∫ ω, highRemainder s n ω ∂law 3 s) := by
  filter_upwards [crest_moments,eventually_gt_atTop 0] with s v hs
  refine (((rare_leg hs).power.prod (v 3)).sqrt).mono (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (integral_nonneg (high_nn s n))]
  have a := crest_power_int hs n 3
  refine le_sqrt_of_sq_le (TailEstimate.integrated a (large_int s n) (high_int hs n)
    (fun ω => pow_nonneg (crest_nn ..) _) (large_nn s n) ?_)
  intro ω
  simp only [highRemainder,largeLeg,ind]
  split <;> simp
  exact le_of_eq (by ring)

def crossingError (n : ℕ) :=
  (8 * logSide n ^ 2)^4 * (sideR n ^ 2)⁻¹

theorem crossingError_pos (n : ℕ) : 0 ≤ crossingError n := by
  unfold crossingError
  positivity

theorem crossingError_decay : PowerDecay crossingError := by
  refine (PowerDecay.inv (f := fun n => sideR n ^ 2) 1 (by decide) ?_).prod
    (((slow_const 8).mul (slow_log.pow 2)).pow 4)
  filter_upwards with n
  rw [pow_one]
  exact le_self_pow₀ (by linarith [sideR_ge n]) (by decide)

theorem room_eventually {a : ℕ → ℕ} (h : subSide (fun n => 2*a n + 1)) :
    ∀ᶠ n in atTop, (a n:ℝ)+2 ≤ 2*sideR n := by
  obtain ⟨d,b,y⟩ := h
  filter_upwards [y] with n g
  have u : 0 < side n := by unfold side; omega
  have l : (2*a n+1)^d ≤ side n^d :=
    (Nat.le_mul_of_pos_right _ u).trans g
  have z := le_of_pow_le_pow_left₀ b.ne' (Nat.zero_le _) l
  unfold sideR
  exact_mod_cast (show a n+2 ≤ 2*side n by omega)

theorem short_le (d : logSide n^2 ≤ rangeStep n) (b : (a:ℝ)+2 ≤ 2*sideR n) (M : ℕ) :
    shortCrest s n M ω ^ 2 ≤ crossingError n +
      4^4 * readClose a M (physical s n ω) + highRemainder s n ω := by
  rcases le_or_gt (peak s n 0 ω) (logSide n ^ 2) with h|h
  · refine le_add_of_le_of_nonneg ((short_good (h.trans d) a M).trans
      (add_le_add ?_ le_rfl)) (high_nn ..)
    have y := peak_nonneg s n 0 ω
    have w := mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 4))
      h y (by have := sideR_pos n; positivity)
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) w 4)
      (sq_nonneg (V n))).trans_eq ?_
    rw [vol_cube,crossingError]
    have := sideR_pos n
    field_simp
    ring
  rw [highRemainder,largeLeg,ind_true h,one_mul]
  exact le_add_of_nonneg_of_le (add_nonneg (crossingError_pos _)
    (mul_nonneg (by norm_num) (readClose_nn ..)))
    (pow_le_pow_left₀ (short_bounds ..).1 (short_bounds ..).2 _)

end Dyadic

end PD3
