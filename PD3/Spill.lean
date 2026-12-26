module

public import PD3.CodeArc

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin TraceArc Pulse MarkedCurrent
variable {s c e : ℝ} {n m a M i : ℕ} {x : Point 3 n} {ω : Ω}

def spill (s : ℝ) (n : ℕ) (ω : Ω) :=
  V n ^ 2 * peak s n 0 ω ^ 14 / rangeStep n ^ 12

theorem spill_nn (s : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ spill s n ω := by
  unfold spill
  positivity

theorem spill_pays (z : rangeStep n ≤ peak s n 0 ω) :
    V n ^ 2 * peak s n 0 ω ^ 2 ≤ spill s n ω := by
  have a := step_pos n
  rw [spill,le_div_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le z 12)
      (sq_nonneg _)).trans_eq (pow_add _ 2 12).symm) (sq_nonneg _)

theorem coded_estimate (s : ℝ) (ω : Ω) (x : Point 3 n) (b : m ≤ volumeN n) :
    |normalizer n * coded x m (physical s n ω) - siteTerm s n (m-1) m x.val ω| ≤
      spill s n ω := by
  by_cases z : peak s n 0 ω ≤ rangeStep n
  · rw [code_actual z,sub_self,abs_zero]
    exact spill_nn ..
  have u := spill_pays (le_of_not_ge z)
  have p : 0 ≤ normalizer n := sq_nonneg _
  have h := coded_unit x b (physical s n ω)
  have q : normalizer n * coded x m (physical s n ω) ≤ spill s n ω := by
    refine (mul_le_of_le_one_right p h.2).trans (le_trans ?_ u)
    rw [normalizer,mul_comm,mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (step_pos n).le (le_of_not_ge z) _) (sq_nonneg _)
  have r : siteTerm s n (m-1) m x.val ω ≤ spill s n ω := by
    unfold siteTerm timeSq
    split
    · refine le_trans ?_ u
      have y := (S_bound (s := s) (ω := ω) x.property m 0).trans
        (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ V n from Nat.cast_le.mpr b) (peak_nonneg ..))
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) y 2
    exact spill_nn ..
  have v : 0 ≤ siteTerm s n (m-1) m x.val ω := by
    unfold siteTerm timeSq
    split <;> positivity
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ v).trans q,(sub_le_self _ (mul_nonneg p h.1)).trans r⟩

end Gap.Wind

end PD3
