module

public import PD3.BillMean

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin PD3.Dyadic
variable {s : ℝ} {n m a M i : ℕ} {ω : Ω} {C : Finset Loc}

theorem shallow_rapid (hs : 0 < s) {u : ℕ → ℕ} (hu : subSide u) :
    Rapid (fun n => ∫ ω, shortEnergy s n (u n) ω ∂law 3 s) := by
  intro k
  have y := short_decay hs hu 1 k (by decide)
  simp only [pow_one] at y
  filter_upwards [y.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [abs_of_nonneg (integral_nonneg (short_nn s n (u n))),mul_comm]
  exact hn

theorem remove_prefix (hs : 0 < s) {a M : ℕ → ℕ} {z : ℕ → ℝ}
    (sh : subSide (fun n => 2*a n+1)) (p : PowerDecay z)
    (v : ∀ᶠ n in atTop, effective s n (a n) (M n) (z n)) :
    PowerDecay (fun n => ∫ ω, shortEnergy s n (M n) ω ∂law 3 s) := by
  refine ((shallow_rapid hs sh).power.add
    (p.prod ((slow_const 4).mul scales_small))).mono ?_
  filter_upwards [v] with n hn
  rw [abs_of_nonneg (integral_nonneg (short_nn s n (M n)))]
  exact compare_short hs hn

end Gap.Wind

end PD3
