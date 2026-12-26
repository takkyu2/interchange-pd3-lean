module

public import PD3.MeanPins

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

def arcMoment (s : ℝ) (n t : ℕ) := before s n (t-1) t
def arcTotal (s : ℝ) (n t : ℕ) := ∑ j ∈ range t, arcMoment s n (j+1)

theorem arcMoment_nn (s : ℝ) (n t : ℕ) : 0 ≤ arcMoment s n t := before_nonneg ..

theorem average_stop (hs : 0 < s) {t : ℕ} (u : 0 < t) (l : t ≤ volumeN n) :
    arcTotal s n t ≤ (8*(t:ℝ)^2) * mean s (stopping t) n 0 := by
  have p := stop_mem u
  let f (j : ℕ) := stopping t ^ 2 * (1-stopping t)^j * before s n (max 0 j) (j+1)
  have fn (j) : 0 ≤ f j := mul_nonneg
    (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr p.2) _)) (before_nonneg ..)
  have v : ∑ j ∈ range t, f j ≤ mean s (stopping t) n 0 := by
    rw [equation_four hs p]
    exact le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (range_mono l)
      (fun j _ _ => fn j)) (integral_nonneg (corr_nn p _ _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  simp only [f,zero_le,max_eq_right,arcMoment,Nat.add_sub_cancel]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (before_nonneg ..) (stop_weight u (mem_range.mp hj))

theorem averaged_arcs :
    ∀ᶠ s : ℝ in atTop, ∃ k : ℕ, ∀ᶠ n in atTop, ∀ t : ℕ, t ≤ volumeN n →
      arcTotal s n t ≤ 8*(t:ℝ)^2 * logSide n ^ k := by
  filter_upwards [mean_uniform,eventually_gt_atTop 0] with s a hs
  obtain ⟨k,b⟩ := a
  refine ⟨k,?_⟩
  filter_upwards [b] with n hn
  intro t l
  rcases Nat.eq_zero_or_pos t with rfl|h
  · simp [arcTotal]
  exact (average_stop hs h l).trans
    (mul_le_mul_of_nonneg_left (hn _ (stop_mem h)) (by positivity))

end Pin

end PD3
