module

public import PD3.Spill

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin TraceArc Pulse MarkedCurrent
variable {s c e : ℝ} {n m a M i : ℕ} {x : Point 3 n} {ω : Ω}

theorem spill_int (hs : 0 < s) (n : ℕ) : Integrable (spill s n) (law 3 s) :=
  ((peak_moment hs n 0 14).1.const_mul (V n^2)).div_const _

theorem spill_max (hs : 0 < s) (n : ℕ) :
    (∫ ω, spill s n ω ∂law 3 s) ≤
      ((14:ℕ).factorial * expBound s * 3^12) * (V n)⁻¹ := by
  unfold spill
  rw [integral_div,integral_const_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (peak_moment hs n 0 14).2 (sq_nonneg _)) (by positivity)).trans_eq ?_
  have h := sideR_pos n
  rw [vol_cube,rangeStep]
  field_simp

theorem spill_small (hs : 0 < s) :
    PowerDecay (fun n => ∫ ω, spill s n ω ∂law 3 s) := by
  have z : PowerDecay (fun n => (V n)⁻¹) := by
    refine PowerDecay.inv 1 (by decide) (Eventually.of_forall fun n => ?_)
    rw [pow_one,vol_cube]
    exact le_self_pow₀ (by linarith [sideR_ge n]) (by decide)
  refine (z.prod (slow_const ((14:ℕ).factorial * expBound s * 3^12))).mono
    (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (integral_nonneg (spill_nn s n))]
  exact spill_max hs n

theorem norm_mod : Moderate normalizer := by
  have d : Moderate rangeStep := by
    exact mod_side.div (g := fun _ => (3:ℝ)) (mod_const ((3:ℝ)⁻¹))
  exact (d.mul mod_volume).pow 2

end Gap.Wind

end PD3
