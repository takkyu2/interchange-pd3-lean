module

public import PD3.LogPrices

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}

def spanRadius (B m n : ℕ) := width B (B^m) (testLevel n)
def topPrice (B m : ℕ) (s : ℝ) (n : ℕ) :=
  wholePrice (side n) B (offset m (testLevel n)) (B^m) (spanRadius B m n)
    (fineLevel n) (lastLevel n) (32*s/thinning n) (thinning n)
def modePrice (B m : ℕ) (s : ℝ) (n : ℕ) :=
  bandPrice B (offset m (testLevel n)) (B^m) (spanRadius B m n)
    (fineLevel n) (lastLevel n) (32*s/thinning n) (thinning n)

def spanAmount (B m : ℕ) (s : ℝ) (n : ℕ) :=
  (spanRadius B m n:ℝ) + 4 * topPrice B m s n +
    4 * ((lastLevel n + 1:ℝ) * modePrice B m s n)
def spanLength (B m : ℕ) (s : ℝ) (n : ℕ) := ⌈spanAmount B m s n⌉₊

theorem active_nonneg (h : 0 < s) (n : ℕ) : 0 ≤ 32*s/thinning n :=
  div_nonneg (by positivity) (thinning_pos n).le

theorem cost_sign (B m : ℕ) (s : ℝ) (n : ℕ) :
    0 ≤ topPrice B m s n ∧ 0 ≤ modePrice B m s n := prices_nonneg ..

theorem whole_rate (B m : ℕ) (h : 0 < s) : Polylog (topPrice B m s) :=
  whole_small (offset_small B m) (width_small B (B^m)) fine_small last_small
    (active_small s) inv_thin (B^m) (active_nonneg h)

theorem band_rate (B m : ℕ) (s : ℝ) : Polylog (modePrice B m s) :=
  band_small (offset_small B m) (width_small B (B^m)) fine_small last_small
    (active_small s) inv_thin (B^m)

theorem span_pos (B m : ℕ) (s : ℝ) (n : ℕ) : 0 ≤ spanAmount B m s n := by
  obtain ⟨p,q⟩ := cost_sign B m s n
  unfold spanAmount
  positivity

theorem span_rate (B m : ℕ) (h : 0 < s) : Polylog (fun n => (spanLength B m s n:ℝ)) := by
  have z : Polylog (spanAmount B m s) :=
    ((width_small B (B^m)).add ((slow_const 4).mul (whole_rate B m h))).add
      ((slow_const 4).mul ((last_small.add (slow_const 1)).mul (band_rate B m s)))
  refine (z.add (slow_const 1)).mono (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (span_pos B m s n)).le

theorem span_dominates (B m : ℕ) (s : ℝ) (n : ℕ) :
    spanRadius B m n ≤ spanLength B m s n ∧
    4 * topPrice B m s n ≤ (spanLength B m s n:ℝ) ∧
    4 * ((lastLevel n + 1:ℝ) * modePrice B m s n) ≤ (spanLength B m s n:ℝ) := by
  obtain ⟨p,q⟩ := cost_sign B m s n
  have k : 0 ≤ (lastLevel n + 1:ℝ) * modePrice B m s n := by positivity
  have l : spanAmount B m s n ≤ (spanLength B m s n:ℝ) := Nat.le_ceil _
  rw [← Nat.cast_le (α := ℝ)]
  unfold spanAmount at l
  exact ⟨by linarith only [l,p,k],by linarith only [l,k,Nat.cast_nonneg (α := ℝ) (spanRadius B m n)],
    by linarith only [l,p,Nat.cast_nonneg (α := ℝ) (spanRadius B m n)]⟩

end Gap.Wind

end PD3
