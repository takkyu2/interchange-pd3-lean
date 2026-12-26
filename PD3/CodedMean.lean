module

public import PD3.SpillBound

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin TraceArc Pulse MarkedCurrent
variable {s c e : ℝ} {n m a M i : ℕ} {x : Point 3 n} {ω : Ω}

theorem coded_mean (hs : 0 < s) (x : Point 3 n) (b : m ≤ volumeN n) :
    normalizer n * (spatialLaw s n).E (coded x m) ≤
      arcMoment s n m + ∫ ω, spill s n ω ∂law 3 s := by
  rw [spatial_E,← integral_const_mul]
  have h := site_int hs n (m-1) m x.property
  have e := integral_mono ((state_integrable s n (coded x m)).const_mul (normalizer n))
    (h.add (spill_int hs n)) (fun ω =>
      sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (coded_estimate s ω x b)).1)
  rw [integral_add' h (spill_int hs n),site_expect hs n (m-1) m x.property] at e
  exact e

theorem clipped_bound (s : ℝ) (ω : Ω) (x : Point 3 n) (a M : ℕ) (b : m ≤ volumeN n) :
    restrictedTerm s n a M m x.val ω ≤ normalizer n *
      clipped x (a+m) M (coded x m) (physical s n ω) + spill s n ω := by
  rw [restrictedTerm,clipped,between_actual,← mul_assoc]
  by_cases l : a+m < life s n x.val ω ∧ life s n x.val ω ≤ M
  · rw [ind_true l,mul_one,mul_one]
    exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (coded_estimate s ω x b)).2
  rw [ind_false l,mul_zero,mul_zero,zero_add]
  exact spill_nn ..

theorem clipped_mean (hs : 0 < s) (x : Point 3 n) (a M : ℕ) (b : m ≤ volumeN n) :
    (∫ ω, restrictedTerm s n a M m x.val ω ∂law 3 s) ≤
      normalizer n * (spatialLaw s n).E (clipped x (a+m) M (coded x m)) +
        ∫ ω, spill s n ω ∂law 3 s := by
  have g := (state_integrable s n (clipped x (a+m) M (coded x m))).const_mul (normalizer n)
  have e := integral_mono (restricted_int hs a M m x.property)
    (g.add (spill_int hs n)) (fun ω => clipped_bound s ω x a M b)
  rw [integral_add' g (spill_int hs n),integral_const_mul] at e
  rw [spatial_E]
  exact e

end Gap.Wind

end PD3
