module

public import PD3.LogLevels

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

include rr in
theorem size_small : Polylog (fun n => size (r n)) := by
  simp only [size,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  exact (((slow_const _).mul rr).add (slow_const _)).pow _

include rr in
theorem mult_small (c : ℕ) : Polylog (fun n => ((c*r n:ℕ):ℝ)) := by
  simp only [Nat.cast_mul]
  exact (slow_const _).mul rr

include kk pp in
theorem wire_small : Polylog (fun n => wireLoss (K n) (p n)) := by
  exact ((slow_const 3).mul (((slow_const 2).add kk).div pp)).add
    ((slow_const 3).mul ((slow_const 1).div pp))

include bj rr in
theorem local_small (R : ℕ) : Polylog (fun n => localLoss B (j n) (2*r n) R) := by
  apply (slow_const (16*pathFactor B^2)).mul
  apply size_small
  simp only [radius,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact ((slow_const _).mul ((slow_const _).mul rr)).add
    ((slow_const _).add ((slow_const _).mul bj))

include bj rr kk pp

theorem site_small (R : ℕ) : Polylog (fun n => siteCost B (j n) R (r n) (K n) (p n)) := by
  have m := size_small (mult_small rr 4)
  exact (((slow_const 6).mul (m.pow 2)).mul (((slow_const 2).add kk).div pp)).add
    (((slow_const 3).mul (local_small bj rr R)).mul ((slow_const 8).mul (wire_small kk pp)))

theorem spatial_small (R : ℕ) :
    Polylog (fun n => spatialLoss B (j n) R (r n) (K n) (p n)) :=
  ((slow_const 8).mul (local_small bj rr R)).mul ((slow_const 8).mul (wire_small kk pp))

include tt

theorem point_small (R : ℕ) :
    Polylog (fun n => pointLoss B (j n) R (r n) (t n) (K n) (p n)) := by
  have h : Polylog (fun n => Moving.resistanceLoss (t n)) :=
    ((slow_const 864).mul (tt.pow 2)).add (slow_const 6912)
  exact ((slow_const 6).mul (site_small bj rr kk pp R)).add
    (((slow_const 3).mul h).mul (spatial_small bj rr kk pp R))

theorem sample_small (R : ℕ) :
    Polylog (fun n => sampleCost B (j n) R (r n) (t n) (K n) (p n)) := by
  have h : Polylog (fun n => ((2*r n+7:ℕ):ℝ)) := by
    simp only [Nat.cast_add,Nat.cast_ofNat]
    exact (mult_small rr 2).add (slow_const _)
  exact ((slow_const 2).mul h).mul ((site_small bj rr kk pp R).add
    (((slow_const 144).mul (tt.pow 2)).mul (spatial_small bj rr kk pp R)))

end Gap.Wind

end PD3
