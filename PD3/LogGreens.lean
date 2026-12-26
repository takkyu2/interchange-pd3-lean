module

public import PD3.LogLocal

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

include kk in
theorem rim_log (z : ∀ n, 0 ≤ K n) :
    Polylog (fun n => log (2*(side n:ℝ)^2*K n+1)) := by
  have y := (((mod_const 2).mul (mod_side.pow 2)).mul kk.moderate).add (mod_const 1)
  apply y.log_small
  exact Eventually.of_forall fun n => le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (z n))

include bj rr tt kk pp

theorem green_small (R : ℕ) :
    Polylog (fun n => greenCost B (j n) R (r n) (t n) (K n) (p n)) := by
  have h : Polylog (fun n => ((r n+16:ℕ):ℝ)) := by
    simp only [Nat.cast_add]
    exact rr.add (slow_const _)
  have y : Polylog (fun n => farCost B (j n) R (r n) (t n) (K n) (p n)) :=
    ((slow_const 2).mul ((slow_const 64).mul (size_small h))).add
      ((slow_const 8).mul (sample_small bj rr tt kk pp R))
  exact ((((slow_const 2).mul rr).add (slow_const 3)).mul
    ((slow_const 2).mul (point_small bj rr tt kk pp R))).add ((slow_const 2).mul y)

theorem delay_small (R : ℕ) :
    Polylog (fun n => delayCost B (j n) R (r n) (t n) (K n) (p n)) :=
  ((slow_const 4000).mul (point_small bj rr tt kk pp R)).mul
    ((green_small bj rr tt kk pp R).pow 2)

theorem winding_small (R : ℕ) (z : ∀ n, 0 ≤ K n) :
    Polylog (fun n => windingCost (side n) B (j n) R (r n) (t n) (K n) (p n)) := by
  have m := (((slow_const 8192).mul ((green_small bj rr tt kk pp R).pow 2)).mul
    ((slow_const 2).add ((slow_const 4).mul kk))).mul ((rim_log kk z).add (slow_const 1))
  exact ((slow_const 2).mul (delay_small bj rr tt kk pp R)).add ((slow_const 2).mul m)

theorem tent_small (R : ℕ) :
    Polylog (fun n => tentCost B (j n) R (r n) (t n) (K n) (p n)) :=
  (((slow_const 54).mul kk).mul (green_small bj rr tt kk pp R)).mul (tt.add (slow_const 1))

theorem base_small (R : ℕ) :
    Polylog (fun n => baseLoss B (j n) R (r n) (t n) (K n) (p n)) := by
  have y := kk.mul (((slow_const 2).mul (site_small bj rr kk pp R)).add
    ((slow_const 54).mul (spatial_small bj rr kk pp R)))
  have i := (((size_small (mult_small rr 2)).mul kk).pow 2).mul
    ((slow_const 4).mul (point_small bj rr tt kk pp R))
  exact ((slow_const 8).mul kk).add ((slow_const 4).mul
    ((slow_const 12).mul ((kk.mul y).add i)))

end Gap.Wind

end PD3
