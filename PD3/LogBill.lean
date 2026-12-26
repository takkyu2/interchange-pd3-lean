module

public import PD3.FastFailures

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}

def bulkRate (B m : ℕ) (s : ℝ) (n : ℕ) :=
  volumeFactor (spanRadius B m n) (spanLength B m s n) (lastLevel n)
    (32*s/thinning n) (topPrice B m s n) (modePrice B m s n)

def lossRate (B m : ℕ) (s : ℝ) (n : ℕ) :=
  errorFactor (V n) (lastLevel n) (32*s/thinning n) (thinning n) (topPrice B m s n)

def clockRate (B m : ℕ) (s δ : ℝ) (n : ℕ) :=
  tunedBill (V n) B m (testLevel n) (side n) (spanLength B m s n)
    (fineLevel n) (lastLevel n) s δ (thinning n) / V n

theorem bulk_small (B m : ℕ) (h : 0 < s) : Polylog (bulkRate B m s) := by
  have a := whole_rate B m h
  have k := active_small s
  have z := (slow_const 5).mul ((((slow_const 729).mul k).mul
    (((slow_const 2).mul (width_small B (B^m))).add (slow_const 1))).pow 2)
  have y := ((((slow_const 27).mul k).mul (span_rate B m h)).pow 2).add (band_rate B m s)
  exact ((slow_const 2).mul a).add
    ((((slow_const 4).mul a).mul (last_small.add (slow_const 1))).mul (y.add z))

theorem loss_moderate (B m : ℕ) (h : 0 < s) : Moderate (lossRate B m s) := by
  have k := (active_small s).moderate.mul mod_volume
  have a := ((slow_const 4).mul (whole_rate B m h)).mul (last_small.add (slow_const 1))
  exact ((mod_const 2).add (a.moderate.mul mod_volume)).mul
    (((mod_const 6).mul (k.pow 2)).mul ((mod_const 1).add (k.div inv_thin.moderate)))

theorem inv_volume : Polylog (fun n => (V n)⁻¹) := by
  refine (slow_const 1).mono (Eventually.of_forall fun n => ?_)
  rw [abs_of_pos (inv_pos.mpr (V_pos n)),← one_div]
  exact (div_le_one (V_pos n)).mpr (by linarith [sideR_ge n,sideR_le_vol n])

theorem clock_small (B m : ℕ) (h : 0 < s) (p : 0 < δ) : Polylog (clockRate B m s δ) := by
  have z := ((rapid_cloud B (B^m)).prod (loss_moderate B m h)).small
  have u := ((bulk_small B m h).add (z.div inv_volume)).add ((marks_small h p).div inv_volume)
  have e (n : ℕ) : clockRate B m s δ n = bulkRate B m s n +
      lossRate B m s n * (2*depthCost B (B^m) (side n) (testLevel n) 1) / V n +
      flagLoss (V n) s δ (thinning n) / V n := by
    unfold clockRate tunedBill bill
    dsimp only
    rw [add_div,add_div,mul_div_cancel_right₀ _ (V_pos n).ne']
    rfl
  rwa [show clockRate B m s δ = _ from funext e]

end Gap.Wind

end PD3
