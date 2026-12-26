module

public import PD3.LogReturn

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Real Toth34.Grid
namespace Gap.Wind
open Canopy
variable {f g : ℕ → ℝ} {B W k n r : ℕ} {s d : ℝ}

def coefficient (s : ℝ) (k : ℕ) (n : ℕ) :=
  4*(32 * logSide n^k + ∫ ω, spill s n ω ∂law 3 s)

theorem coefficient_small (hs : 0 < s) (k : ℕ) : Polylog (coefficient s k) := by
  have z := (spill_small hs).limit.abs
  rw [abs_zero] at z
  exact (slow_const 4).mul (((slow_const 32).mul (slow_log.pow k)).add
    ((slow_const 1).mono (z.eventually (ge_mem_nhds zero_lt_one))))

theorem log_term (hs : 0 < s) (k : ℕ) {g c e : ℕ → ℝ} (u : Polylog g)
    (h : Tendsto (fun n => g n * coefficient s k n * c n) atTop (𝓝 0))
    (p : Rapid e) :
    Tendsto (fun n => g n * termPrice s n (c n) (e n) (logSide n^k)) atTop (𝓝 0) := by
  have d := (((p.prod norm_mod).power.prod (slow_const 4)).add (spill_small hs)).prod u
  have l := h.add d.limit
  rw [add_zero] at l
  refine l.congr' (Eventually.of_forall fun n => ?_)
  unfold coefficient termPrice
  ring

end Gap.Wind

end PD3
