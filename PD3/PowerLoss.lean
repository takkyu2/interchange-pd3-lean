module

public import PD3.ScatterPolylog
public import PD3.SpectrumSelect
public import PD3.RankLog

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots Current Current.PeriodFlow Grid
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m : ℕ}


/-- Every fixed power of the marked scatter is integrable. The same
clock word determines both the permutation and all the displacements. -/
theorem power_limit (hs : 0 < s) (d : Fin 3) (P : Finset (Point 3 n)) (r : ℕ) :
    Integrable (fun ω => actualScatter s d P ω ^ r) (law 3 s) ∧
    Tendsto (fun m => (joint (gates n s m)).E (fun w => trialScatter s d P m w ^ r)) atTop
      (𝓝 (∫ ω, actualScatter s d P ω ^ r ∂law 3 s)) := by
  have e := trial_word (n := n) hs (k := 2*r) (C := (2*(Fintype.card (Point 3 n):ℝ)^2)^r)
    (by positivity) (fun w => wordScatter d P w ^ r) (fun w => by
      rw [abs_pow,pow_mul,← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (wordScatter_bound d P w) r)
  simp only [scatter_history,trial,trialScatter_eq] at e
  exact e

theorem winding_int (hs : 0 < s) (n r : ℕ) :
    Integrable (fun ω => Phi s n ω ^ r) (law 3 s) := by
  have i := (power_limit (n := n) hs 0 ∅ r).1.div_const (V n ^ r)
  simpa only [scatter_Phi,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero r (V_pos n).ne')] using i

end MeshLift

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}
open Current.Moment

theorem tolerance_small (e : ℕ) : Polylog (fun n => tolerance e (volumeN n)) := by
  have a : Polylog (fun n => deletionDepth (volumeN n)) :=
    (slow_const 2).mul ((mod_volume.add (mod_const 1)).log_small
      (Eventually.of_forall fun n => le_add_of_nonneg_left (V_pos n).le))
  have b : Polylog (fun n => Current.Moment.scale e (volumeN n)) :=
    (slow_const _).mul (a.add (slow_const 1))
  have c : Polylog (fun n => Current.Moment.derivative e (Current.Moment.scale e (volumeN n))) :=
    (b.mul (slow_const _)).mul (slow_const _)
  exact (slow_const 8).mul (((slow_const (master e)).add (c.add (c.pow 2))).add (slow_const 1))

def currentPrice (B m e : ℕ) (s : ℝ) (n : ℕ) :=
  Spectrum.price (side n) B (offset m (testLevel n)) (B^m) (spanRadius B m n)
    (fineLevel n) (lastLevel n) e (32*s/thinning n) (thinning n)

theorem current_small (B m e : ℕ) (h : 0 < s) : Polylog (currentPrice B m e s) := by
  have bj := offset_small B m
  have rr := width_small B (B^m)
  have kk := active_small s
  have τ := dual_small fine_small last_small
  have h₀ := square_small bj rr fine_small kk inv_thin (B^m)
  have h₁ := anchor_small bj rr fine_small kk inv_thin (B^m)
  have h₂ := spatial_small bj rr kk inv_thin (B^m)
  have h₃ := ((slow_const 2).mul h₂).add ((slow_const 432).mul h₀)
  have ar := (((slow_const 12).mul (kk.pow 2)).mul
    (((slow_const (e:ℝ)).mul (size_small (mult_small rr 4))).mul ((slow_const 2).mul h₀)))
  have op := (dense_small bj rr fine_small kk inv_thin (B^m)).add ((slow_const 4).mul ar)
  have f := (slow_const 5).mul ((((slow_const 729).mul kk).mul
    (((slow_const 2).mul rr).add (slow_const 1))).pow 2)
  exact (((whole_rate B m h).add (band_rate B m s)).add f).add
    ((magnitude_small op (((slow_const 48).mul τ).mul h₂) ((slow_const 144).mul h₁)).add
      (magnitude_small op (((slow_const 96).mul τ).mul h₃) ((slow_const 18432).mul h₀)))

def modeWeight (B m e : ℕ) (s : ℝ) (n : ℕ) :=
  Spectrum.weight (volumeN n) (lastLevel n) e (currentPrice B m e s n)

theorem modeWeight_one (B m e : ℕ) (s : ℝ) (n : ℕ) : 1 ≤ modeWeight B m e s n :=
  Spectrum.weight_one _ _ _ (Spectrum.price_pos ..)

theorem modeWeight_small (B m e : ℕ) (h : 0 < s) : Polylog (modeWeight B m e s) :=
  (slow_const 1).add ((((tolerance_small e).mul (last_small.add (slow_const 2))).mul
    (current_small B m e h)).mul (slow_const _))

end Gap.Wind

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}
open Current.Moment

def pinRange (B m e : ℕ) (s : ℝ) (n : ℕ) :=
  spanRadius B m n + ⌈modeWeight B m e s n⌉₊

theorem range_dominates (B m e : ℕ) (s : ℝ) (n : ℕ) :
    spanRadius B m n ≤ pinRange B m e s n ∧
      modeWeight B m e s n ≤ (pinRange B m e s n:ℝ) := by
  simp only [pinRange,Nat.cast_add]
  exact ⟨Nat.le_add_right ..,(Nat.le_ceil _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩

theorem range_small (B m e : ℕ) (h : 0 < s) :
    Polylog (fun n => (pinRange B m e s n:ℝ)) := by
  simp only [pinRange,Nat.cast_add]
  refine (width_small B (B^m)).add ?_
  refine ((modeWeight_small B m e h).add (slow_const 1)).mono ?_
  filter_upwards with n
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans (modeWeight_one B m e s n))).le

theorem needed_small (B m e : ℕ) (h : 0 < s) :
    Polylog (fun n => (lengthNeeded e (pinRange B m e s n):ℝ)) := by
  simp only [lengthNeeded,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  exact (slow_const _).mul (((slow_const 2).mul (range_small B m e h)).add (slow_const 1))

def extras (B m e : ℕ) (a : Levels) (s : ℝ) (n : ℕ) :=
  pinLimit a (testLevel n) (lengthNeeded e (pinRange B m e s n)) 0+1

theorem extras_small (B m e : ℕ) (a : Levels) (h : 0 < s) :
    Polylog (extras B m e a s) :=
  (((((slow_const 2).mul (needed_small B m e h)).add (slow_const 2)).add
    ((slow_const 2).mul (cap_small a))).add (slow_const (↑(0:ℕ)))).add (slow_const 1)

end Gap.Wind

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}
open Current.Moment

theorem rapid_at_test_level (B R : ℕ) (D : ℝ) :
    Rapid (fun n => depthCost B R (side n) (testLevel n) D) :=
  rapid_depth B R D (Eventually.of_forall tests_lower)

theorem slow_normal (B m e : ℕ) (h : 0 < s) :
    Polylog (fun n => Spectrum.normal (volumeN n) (pinRange B m e s n) (lastLevel n) e
      (32*s/thinning n) (modeWeight B m e s n) (currentPrice B m e s n)) := by
  have k := (last_small.add (slow_const 1)).mul
    ((((slow_const 27).mul (active_small s)).mul (range_small B m e h)).pow 2)
  exact ((((tolerance_small e).mul (last_small.add (slow_const 2))).mul
    (modeWeight_small B m e h)).mul (current_small B m e h)).mul ((slow_const 1).add k)

theorem mod_penalty (B m e : ℕ) (h : 0 < s) :
    Moderate (fun n => Spectrum.penalty (volumeN n) (lastLevel n) e (V n)
      (32*s/thinning n) (modeWeight B m e s n)) := by
  have z := ((mod_const 1).add mod_volume).mul ((mod_const 6).mul
    (((active_small s).moderate.mul mod_volume).pow 2))
  exact ((((tolerance_small e).mul (last_small.add (slow_const 2))).mul
    (modeWeight_small B m e h)).moderate.mul z)

end Gap.Wind

end PD3
