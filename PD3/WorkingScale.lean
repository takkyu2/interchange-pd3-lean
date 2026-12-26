module

public import PD3.AsymptoticExchange
public import PD3.MassIdentification

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Toth34.Grid Toth34.Slots Gap Gap.Canopy Two
namespace Pulse

set_option synthInstance.maxSize 512
variable {B J j j₀ R k g r n : ℕ} {s d t low : ℝ} {P : Profile B}
/-- Simultaneously for all fixed positive multiples of the exchange cutoff.
The time threshold is independent of the number of sampled points. -/
theorem scales :
    ∀ᶠ s : ℝ in atTop, ∃ (R : ℕ → ℕ) (ε : ℕ → ℝ),
      Tendsto R atTop atTop ∧ Tendsto (fun n => (R n:ℝ) / V n) atTop (𝓝 0) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ c : ℕ, 0 < c → Tendsto (fun n => torusTail 3 s (c * R n) n)
        atTop (𝓝 (theta 3 s))) ∧
      (∀ᶠ n in atTop, Exchange (spatialLaw s n) (R n) (ε n)) := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  have z : 8^111 ≤ B := le_max_right ..
  obtain ⟨_,P,_⟩ := (Gap.adapt b a z).exists
  obtain ⟨l,h,w⟩ := window_scale b P.a
  have k : 0 < period B := by linarith [big_period b]
  filter_upwards [exchange b a z,polynomial_tail (period B) k] with s u v
  refine ⟨window B,fun n => 205/base B n,l,h,(base_top (by omega : 1 < B)).const_div_atTop _,
    fun c e => v _ ?_ (w c),u⟩
  exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left (window B n) e) l

end Pulse

end PD3
