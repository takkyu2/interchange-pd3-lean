module

public import PD3.SpanControl

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B m n : ℕ} {s δ : ℝ}

theorem tune_large (b : 100000 ≤ B) (a : Levels) (h : 0 < s) (r : 16 ≤ B^m) :
    ∀ᶠ n in atTop, tuned B m (testLevel n) (side n) (level B n) (spanLength B m s n)
      (fineLevel n) (lastLevel n) s (thinning n) := by
  have cost := (((slow_const 8).mul (whole_rate B m h)).mul
    (last_small.add (slow_const 1))).mul (band_rate B m s)
  filter_upwards [last_end,offset_fits b a m,cost.lt_side,
    ((slow_const 4).mul (span_rate B m h)).lt_side] with n e l k y
  obtain ⟨v,x,u⟩ := span_dominates B m s n
  have z : 4*spanLength B m s n < side n := by
    unfold sideR at y
    exact_mod_cast (lt_of_le_of_lt (le_abs_self _) y)
  exact ⟨l,r,v,z,thinning_pos _,thinning_half _,top_fine _,e,x,u,
    (le_abs_self _).trans k.le⟩

def auxCount (B m : ℕ) (a : Levels) (s : ℝ) (n : ℕ) :=
  pinLimit a (testLevel n) (spanLength B m s n) 0

theorem aux_small (B m : ℕ) (a : Levels) (h : 0 < s) : Polylog (auxCount B m a s) :=
  ((((slow_const 2).mul (span_rate B m h)).add (slow_const 2)).add
    ((slow_const 2).mul (cap_small a))).add (slow_const (↑(0:ℕ)))

theorem sideR_le_vol (n : ℕ) : sideR n ≤ V n := by
  rw [vol_cube]
  exact le_self_pow₀ (by linarith [sideR_ge n]) (by decide)

theorem small_pins (B m : ℕ) (a : Levels) (h : 0 < s) :
    ∀ᶠ n in atTop, ∀ H : ℕ, 4*(H:ℝ)^2 ≤ V n →
      pinLimit a (testLevel n) (spanLength B m s n) H ^ 2 ≤ V n := by
  filter_upwards [((slow_const 4).mul ((aux_small B m a h).pow 2)).lt_side] with n e
  intro H b
  have u : 4*auxCount B m a s n^2 ≤ V n :=
    ((le_abs_self _).trans e.le).trans (sideR_le_vol n)
  rw [show pinLimit a (testLevel n) (spanLength B m s n) H = auxCount B m a s n + H by
    simp [auxCount,pinLimit]]
  nlinarith only [b,u,sq_nonneg (auxCount B m a s n - H)]

end Gap.Wind

end PD3
