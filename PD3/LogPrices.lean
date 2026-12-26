module

public import PD3.LogGreens

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real
namespace Gap.Wind
open Toth34.Grid Canopy Probe Probe.Layout
variable {B R : ℕ} {j r t τ d : ℕ → ℕ} {p K : ℕ → ℝ}

variable (bj : Polylog (fun n => ((B^j n:ℕ):ℝ)))
  (rr : Polylog (fun n => (r n:ℝ))) (tt : Polylog (fun n => (t n:ℝ)))
  (ττ : Polylog (fun n => (τ n:ℝ)))
  (kk : Polylog K) (pp : Polylog (fun n => (p n)⁻¹))

theorem magnitude_small {f g h : ℕ → ℝ} (x : Polylog f) (y : Polylog g) (z : Polylog h) :
    Polylog (fun n => magnitude (f n) (g n) (h n)) :=
  (x.abs.add y.abs).add z.abs

include tt in
theorem center_small : Polylog (fun n => Tent.centerLoss (t n)) :=
  ((slow_const 98784).mul (tt.pow 2)).add (slow_const 124416)

include tt ττ in
theorem dual_small : Polylog (fun n => Tent.dualLoss (τ n) (t n)) :=
  (slow_const 3).mul (((slow_const 1679616).mul (ττ.pow 2)).add
    ((slow_const 1024).mul (center_small tt)))

include bj rr tt kk pp

theorem anchor_small (R : ℕ) :
    Polylog (fun n => anchorLoss B (j n) R (r n) (t n) (K n) (p n)) :=
  ((slow_const 2).mul (sample_small bj rr tt kk pp R)).add
    ((slow_const 4608).mul (spatial_small bj rr kk pp R))

theorem square_small (R : ℕ) :
    Polylog (fun n => squareLoss B (j n) R (r n) (t n) (K n) (p n)) :=
  (((slow_const 2).mul (center_small tt)).mul (spatial_small bj rr kk pp R)).add
    ((slow_const 54).mul (anchor_small bj rr tt kk pp R))

theorem dense_small (R : ℕ) :
    Polylog (fun n => denseLoss B (j n) R (r n) (t n) (K n) (p n)) := by
  have a := spatial_small bj rr kk pp R
  have k := ((slow_const 2).mul a).add ((slow_const 432).mul (square_small bj rr tt kk pp R))
  have u := a.add ((slow_const 2).mul k)
  have z := (((slow_const 2).mul (site_small bj rr kk pp R)).add ((slow_const 54).mul a)).add
    (((slow_const 2).mul (local_small bj rr R)).mul u)
  have y := (slow_const 12).mul (((kk.pow 2).mul z).add (kk.mul ((slow_const 4).div pp)))
  exact ((slow_const 8).mul kk).add ((slow_const 4).mul y)

include ττ

theorem whole_small (R : ℕ) (z : ∀ n, 0 ≤ K n) :
    Polylog (fun n => wholePrice (side n) B (j n) R (r n) (t n) (τ n) (K n) (p n)) := by
  have h := winding_small bj rr tt kk pp R z
  exact ((slow_const 3).add ((slow_const 2).mul h.abs)).mul
    (magnitude_small (dense_small bj rr tt kk pp R)
      (((slow_const 48).mul (dual_small tt ττ)).mul (spatial_small bj rr kk pp R))
      ((slow_const 144).mul (anchor_small bj rr tt kk pp R)))

theorem band_small (R : ℕ) :
    Polylog (fun n => bandPrice B (j n) R (r n) (t n) (τ n) (K n) (p n)) := by
  have h := delay_small bj rr tt kk pp R
  have e := square_small bj rr tt kk pp R
  have u := ((slow_const 2).mul (spatial_small bj rr kk pp R)).add ((slow_const 432).mul e)
  exact (((slow_const 3).add ((slow_const 4).mul h.abs)).mul
    (magnitude_small (dense_small bj rr tt kk pp R)
      (((slow_const 96).mul (dual_small tt ττ)).mul u)
      ((slow_const 18432).mul e))).add
        ((slow_const 4).mul ((tent_small bj rr tt kk pp R).pow 2))

end Gap.Wind

end PD3
