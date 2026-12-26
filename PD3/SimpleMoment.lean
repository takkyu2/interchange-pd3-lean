module

public import PD3.SimpleAdd

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open MeshLift Current Toth34.Route
set_option synthInstance.maxSize 512
variable {s p : ℝ} {n j : ℕ} {ω : Ω} {x : Point 3 n} {P : Finset (Point 3 n)}

open Gap.Wind Real
variable {a : ℝ}

theorem arc_zero (s : ℝ) (n : ℕ) : arcMoment s n 0 = 0 := by
  simp [arcMoment,before,boxX,S]

theorem arc_charge (hs : 0 < s) (n t : ℕ) :
    ((t:ℝ)+1) * arcMoment s n t ≤ 4 * arcTotal s n t := by
  have b (j) (hj : j ∈ range (t+1)) :
      arcMoment s n t ≤ 2 * (arcMoment s n j + arcMoment s n (t+1-1-j)) := by
    have y := arc_split hs n j (t+1-1-j)
    rwa [show j+(t+1-1-j) = t by have := mem_range.mp hj; omega] at y
  have a := sum_le_sum b
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_range_reflect,
    sum_range_succ',arc_zero,add_zero] at a
  push_cast at a
  unfold arcTotal
  linarith only [a]

theorem simple_of_average (hs : 0 < s) {t : ℕ} {y : ℝ}
    (b : arcTotal s n t ≤ 8*(t:ℝ)^2*y) :
    arcMoment s n t ≤ 32*(t:ℝ)*y := by
  rcases Nat.eq_zero_or_pos t with z|p
  · simp [z,arc_zero]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr p : (0:ℝ) < t)
  linarith only [arcMoment_nn s n t,arc_charge hs n t,b]

/-- Time is fixed first and the estimate is simultaneous in the integer
duration, up through the full volume. The final return step is included. -/
theorem simple_moment :
    ∀ᶠ s : ℝ in atTop, ∃ k : ℕ, ∀ᶠ n in atTop, ∀ t : ℕ, t ≤ volumeN n →
      arcMoment s n t ≤ 32*(t:ℝ)*logSide n ^ k := by
  filter_upwards [averaged_arcs,eventually_gt_atTop 0] with s h hs
  obtain ⟨k,y⟩ := h
  exact ⟨k,y.mono fun _ u t l => simple_of_average hs (u t l)⟩

end Pin

end PD3
