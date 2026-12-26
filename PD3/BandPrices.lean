module

public import PD3.BandCosts
public import PD3.LogBill

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Probe Current.Resol Real
variable {a x y z v ε γ K : ℝ} {i j h : ℤ} {A H O r : ℕ}

open Canopy Wind
variable {B k J : ℕ} {δ u : ℝ}

open Probe.Layout
variable {ρ : ℝ}

variable {j r₀ t τ : ℕ → ℕ} {p F : ℕ → ℝ}
variable (bj : Polylog (fun n => ((B^j n:ℕ):ℝ)))
  (rr : Polylog (fun n => (r₀ n:ℝ))) (tt : Polylog (fun n => (t n:ℝ)))
  (ττ : Polylog (fun n => (τ n:ℝ)))
  (kk : Polylog F) (pp : Polylog (fun n => (p n)⁻¹))

include bj rr kk pp

theorem batch_small (R : ℕ) {E : ℕ → ℝ} (h : Polylog E) :
    Polylog (fun n => batchPrice B (j n) R (r₀ n) (F n) (p n) 1 (E n)) :=
  ((slow_const 1).mul (((slow_const 2).mul (site_small bj rr kk pp R)).add
    ((slow_const 54).mul (spatial_small bj rr kk pp R)))).add
    (((slow_const 2).mul (local_small bj rr R)).mul h)

include tt ττ

theorem drift_small (R : ℕ) :
    Polylog (fun n => driftPrice B (j n) R (r₀ n) (t n) (τ n) (F n) (p n)) := by
  have e := spatial_small bj rr kk pp R
  have z := ((kk.pow 2).mul (batch_small bj rr kk pp R e)).add (kk.mul ((slow_const 4).div pp))
  exact magnitude_small (((slow_const 2).mul kk).add ((slow_const 6).mul z))
    (((slow_const 6).mul (dual_small tt ττ)).mul e)
    ((slow_const 18).mul (anchor_small bj rr tt kk pp R))

theorem thin_small (R : ℕ) :
    Polylog (fun n => thinPrice B (j n) R (r₀ n) (t n) (τ n) (F n) (p n)) := by
  have e := square_small bj rr tt kk pp R
  have u := ((slow_const 2).mul (spatial_small bj rr kk pp R)).add ((slow_const 432).mul e)
  have z := ((kk.pow 2).mul (batch_small bj rr kk pp R ((slow_const 2).mul u))).add
    (kk.mul ((slow_const 4).div pp))
  exact magnitude_small (((slow_const 8).mul kk).add ((slow_const 48).mul z))
    (((slow_const 96).mul (dual_small tt ττ)).mul u)
    ((slow_const 18432).mul e)

theorem mid_small (R : ℕ) (M : ℝ) :
    Polylog (fun n => midPrice (side n) B (j n) R (r₀ n) (t n) (τ n) (F n) (p n) M) := by
  have f := green_small bj rr tt kk pp R
  have w := (slow_const M).mul (f.add (slow_const 3))
  have g := (slow_const 1).add kk
  have c := (g.mul ((slow_const 125).mul (f.pow 2))).add f
  have x := (((((slow_const 64).mul (w.pow 2)).mul (f.add slow_log)).add
    ((slow_const 8).mul (((slow_const M).mul c).pow 2))).add
    ((slow_const 4).mul (w.pow 2))).mul g
  exact ((slow_const 2).mul slow_log).mul ((kk.add x).abs.add
    ((slow_const 2).mul (drift_small bj rr tt ττ kk pp R)))


omit ττ in
theorem ceiling_small (R : ℕ) :
    Polylog (fun n => Layout.ceiling B (j n) R (r₀ n) (t n) (F n) (p n)) :=
  (((slow_const 729).mul kk).mul (((slow_const 2).mul rr).add (slow_const 1))).add
    (tent_small bj rr tt kk pp R).abs

theorem restored_small (R : ℕ) :
    Polylog (fun n => restored (side n) B (j n) R (r₀ n) (t n) (τ n) (F n) (p n)) := by
  have h := delay_small bj rr tt kk pp R
  have y := (((slow_const 1).add kk).pow 2).mul h
  have z := ((slow_const 3).add ((slow_const 16).mul h.abs)).add ((slow_const 12).mul y.abs)
  exact (z.mul (thin_small bj rr tt ττ kk pp R)).add
    (((slow_const 8).mul (ceiling_small bj rr tt kk pp R)).mul
    (mid_small bj rr tt ττ kk pp R 90).abs)

omit bj rr tt ττ kk pp

theorem primary_small (B m : ℕ) (h : 0 < s) : Polylog (primary B m s) := by
  have k := active_small s
  have f := bulk_small B m h
  have b := band_rate B m s
  have r := width_small B (B^m)
  have z := (slow_const 5).mul ((((slow_const 729).mul k).mul
    (((slow_const 2).mul r).add (slow_const 1))).pow 2)
  have y := (((((slow_const 27).mul k).mul (span_rate B m h)).pow 2).add b).add z
  have u := ((slow_const 1).add f).add
    (((slow_const 2).mul (last_small.add (slow_const 1))).mul (y.add (b.mul f)))
  exact (restored_small (offset_small B m) r fine_small last_small k inv_thin (B^m)).mul u

theorem ceiling_rate (B m : ℕ) (s : ℝ) : Polylog (ceilingPrice B m s) :=
  ceiling_small (offset_small B m) (width_small B (B^m)) fine_small
    (active_small s) inv_thin (B^m)

theorem hazard_bound (B m : ℕ) (h : 0 < s) : Moderate (hazard B m s) := by
  have k := active_small s
  have y := k.moderate.mul mod_volume
  have H := (restored_small (offset_small B m) (width_small B (B^m)) fine_small last_small k
    inv_thin (B^m)).moderate
  have E := loss_moderate B m h
  have Q := ((mod_const 6).mul (y.pow 2)).mul ((mod_const 1).add (y.div inv_thin.moderate))
  have Y := E.add ((((slow_const 2).mul (last_small.add (slow_const 1))).moderate).mul
    (((band_rate B m s).moderate.mul E).add (mod_volume.mul Q)))
  have D := ((mod_const 3).mul (y.pow 2)).add
    ((mod_const 9).mul ((ceiling_rate B m s).moderate.pow 2))
  exact (H.mul Y).add ((mod_volume.mul D).mul
    ((mod_const 1).add ((((mod_const 2).mul k.moderate).mul mod_volume).div inv_thin.moderate)))


end CurrentBand
end Gap

end PD3
