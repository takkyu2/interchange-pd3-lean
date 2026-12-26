module

public import PD3.HighRemainder

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Gap Gap.Wind Pin TraceArc MarkedCurrent
set_option synthInstance.maxSize 512
variable {s c e : ℝ} {n a M i j t : ℕ} {ω : Ω} {x y : Point 3 n}

def readSquare (s : ℝ) (n : ℕ) := (spatialLaw s n).E (fun σ => readTotal σ ^ 2)

def endError (s : ℝ) (n : ℕ) (e : ℝ) :=
  crossingError n + (4^4 * 4) * (readBound n ^ 2 * e) +
    ∫ ω, highRemainder s n ω ∂law 3 s

theorem end_decay {e : ℕ → ℝ} (b : PowerDecay (fun n => ∫ ω, highRemainder s n ω ∂law 3 s))
    (d : Rapid e) : PowerDecay (fun n => endError s n (e n)) :=
  (crossingError_decay.add (((d.prod (read_moderate.pow 2)).prod (mod_const (4^4*4))).power)).add b

theorem excursion_mean (hs : 0 < s) (d : logSide n ^ 2 ≤ rangeStep n)
    (b : (a:ℝ)+2 ≤ 2*sideR n) (h : LinkTest s n a M c e) :
    (∫ ω, shortCrest s n M ω ^ 2 ∂law 3 s) ≤
      (4^4*4)*(readSquare s n * c) + endError s n e := by
  have j := (state_integrable s n (readClose a M)).const_mul ((4:ℝ)^4)
  have k := integrable_const (μ := law 3 s) (crossingError n)
  have m := integral_mono (short_int_pow hs n M 1) ((k.add j).add (high_int hs n))
    (fun ω => short_le d b M)
  simp only [Pi.add_apply] at m
  have y : Integrable (fun ω => crossingError n + 4^4 * readClose a M (physical s n ω))
      (law 3 s) := k.add j
  rw [integral_add y (high_int hs n),integral_add k j,integral_const_mul,
    ← spatial_E s n (readClose a M)] at m
  simp only [integral_const,probReal_univ,one_smul] at m
  unfold readSquare endError
  linarith only [m,close_bound h]

theorem short_crest_power_bound :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k → ∃ z : ℕ → ℝ, PowerDecay z ∧
      ∀ᶠ n in atTop, ∀ M : ℕ, M^k * side n ≤ volumeN n ^ k →
        (∫ ω, shortCrest s n M ω ^ 2 ∂law 3 s) ≤ z n := by
  filter_upwards [link_powers,decoded_slow,high_decay,eventually_gt_atTop 0] with s v u y hs
  intro k p
  obtain ⟨a,c,e,b,d,r,h⟩ := v k p
  refine ⟨_,((d.prod u).prod (slow_const (4^4*4))).add (end_decay y r),?_⟩
  filter_upwards [h,room_eventually b,readable] with n hn f g
  exact fun M m => excursion_mean hs g f (hn.2.2 M m)

theorem short_crest_log_bound :
    ∀ᶠ s : ℝ in atTop, ∀ r : ℕ, ∃ (ℓ : ℕ) (z : ℕ → ℝ), Tendsto z atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ M : ℕ, M * logSide n^ℓ ≤ V n →
        logSide n^r * (∫ ω, shortCrest s n M ω ^ 2 ∂law 3 s) ≤ z n := by
  filter_upwards [log_link,decoded_slow,high_decay,eventually_gt_atTop 0] with s v u y hs
  intro r
  obtain ⟨ℓ,a,c,e,b,d,z,h⟩ := v (fun n => logSide n^r * readSquare s n) ((slow_log.pow r).mul u)
  have q := (d.const_mul (4^4*4)).add (((end_decay y z).prod (slow_log.pow r)).limit)
  rw [mul_zero,add_zero] at q
  refine ⟨ℓ,_,q,?_⟩
  filter_upwards [h,room_eventually b,readable] with n hn f g
  intro M m
  refine (mul_le_mul_of_nonneg_left (excursion_mean hs g f (hn.2.2 M m))
    (pow_nonneg (logSide_nn n) r)).trans_eq ?_
  ring

end Dyadic

namespace Dyadic
open Gap Gap.Wind Pin TraceArc MarkedCurrent
set_option synthInstance.maxSize 512
variable {s c e : ℝ} {n a M i j t : ℕ} {ω : Ω} {x y : Point 3 n}
open Real TailEstimate

theorem crest_integrable (hs : 0 < s) (n k : ℕ) :
    Integrable (fun ω => crest s n ω ^ k) (law 3 s) := by
  cases k with
  | zero => simpa only [pow_zero] using (integrable_const (μ := law 3 s) (1:ℝ))
  | succ k => exact crest_power_int hs n k

theorem crest_slow_all :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ,
      Polylog (fun n => ∫ ω, crest s n ω ^ k ∂law 3 s) := by
  filter_upwards [crest_moments] with s h
  intro k
  cases k with
  | zero => simpa using slow_const 1
  | succ k => exact h k

theorem short_lift (hs : 0 < s) (n M k : ℕ) :
    (∫ ω, shortCrest s n M ω ^ (k+1) ∂law 3 s)^2 ≤
    (∫ ω, crest s n ω ^ (k*2) ∂law 3 s) *
    (∫ ω, shortCrest s n M ω ^ 2 ∂law 3 s) := by
  refine integrated (crest_integrable hs n (k*2)) (short_int_pow hs n M 1)
    (short_int_pow hs n M k) (fun ω => pow_nonneg (crest_nn ..) _)
    (fun _ => sq_nonneg _) (fun ω => ?_)
  rw [pow_succ (shortCrest ..) k,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (short_bounds ..).1 (short_bounds ..).2 _) (sq_nonneg _)

/-- Uniform over all admissible durations and all the simple segments in
one realization. No moment-dependent lower bound on the time. -/
theorem short_crest_powers :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, 0 < k → ∀ e : ℕ, ∃ z : ℕ → ℝ, PowerDecay z ∧
      ∀ᶠ n in atTop, ∀ M : ℕ, M^k * side n ≤ volumeN n ^ k →
        (∫ ω, shortCrest s n M ω ^ (e+1) ∂law 3 s) ≤ z n := by
  filter_upwards [short_crest_power_bound,crest_slow_all,eventually_gt_atTop 0] with s b v hs
  intro k u e
  obtain ⟨z,d,h⟩ := b k u
  refine ⟨_,(d.prod (v (e*2))).sqrt,?_⟩
  filter_upwards [h] with n hn
  intro M m
  refine le_sqrt_of_sq_le ((short_lift hs n M e).trans ?_)
  exact mul_le_mul_of_nonneg_left (hn M m)
    (integral_nonneg (fun ω => pow_nonneg (crest_nn ..) _))

theorem short_crest_log :
    ∀ᶠ s : ℝ in atTop, ∀ e r : ℕ, ∃ ℓ : ℕ, ∀ M : ℕ → ℕ,
      (∀ᶠ n in atTop, M n * logSide n^ℓ ≤ V n) →
      Tendsto (fun n => logSide n^r *
        ∫ ω, shortCrest s n (M n) ω ^ (e+1) ∂law 3 s) atTop (𝓝 0) := by
  filter_upwards [short_crest_log_bound,crest_slow_all,eventually_gt_atTop 0] with s b v hs
  intro e r
  obtain ⟨k,y⟩ := v (e*2)
  obtain ⟨ℓ,z,t,a⟩ := b (r*2+k)
  have g := t.sqrt
  rw [sqrt_zero] at g
  refine ⟨ℓ,fun M h => squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (pow_nonneg (logSide_nn n) r)
      (integral_nonneg fun ω => pow_nonneg (short_bounds ..).1 _)) ?_ g⟩
  filter_upwards [a,y,h] with n hn l u
  apply le_sqrt_of_sq_le
  rw [mul_pow,← pow_mul]
  refine (mul_le_mul_of_nonneg_left (short_lift hs n (M n) e)
    (pow_nonneg (logSide_nn n) _)).trans (le_trans ?_ (hn _ u))
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans l.2) (integral_nonneg fun ω => sq_nonneg _))
    (pow_nonneg (logSide_nn n) _)

end Dyadic

end PD3
