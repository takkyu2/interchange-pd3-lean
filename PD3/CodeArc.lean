module

public import PD3.RemovePrefix
public import PD3.ArcReadout

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin TraceArc Pulse MarkedCurrent
variable {s c e : ℝ} {n m a M i : ℕ} {x : Point 3 n} {ω : Ω}

def rangeStep (n : ℕ) := sideR n / 3
def normalizer (n : ℕ) := (rangeStep n * V n)^2
def coded (x : Point 3 n) (m : ℕ) (σ : State n) :=
  if Long σ x (m-1) then (sumTo σ (decode n (rangeStep n)) x m / V n)^2 else 0

theorem step_pos (n : ℕ) : 0 < rangeStep n := div_pos (sideR_pos n) (by norm_num)

theorem step_short (n : ℕ) : 2 * rangeStep n < side n := by
  change 2 * (sideR n/3) < sideR n
  linarith [sideR_pos n]

theorem coded_initial (x : Point 3 n) (m : ℕ) :
    LocalTest x m (coded x m) := by
  intro α β h
  have l : Long α x (m-1) ↔ Long β x (m-1) := by
    unfold Long
    exact forall_congr' fun j => forall_congr' fun hj => by rw [h (j+1) (by omega)]
  have d : sumTo α (decode n (rangeStep n)) x m =
      sumTo β (decode n (rangeStep n)) x m := by
    unfold sumTo Splice.paid
    refine sum_congr rfl fun j hj => ?_
    have u := mem_range.mp hj
    simpa only [iterate_succ_apply'] using
      congrArg₂ (decode n (rangeStep n)) (h j u.le) (h (j+1) u)
  rw [coded,coded,l,d]

theorem coded_nn (x : Point 3 n) (m : ℕ) (σ : State n) :
    0 ≤ coded x m σ := by unfold coded; split <;> positivity

theorem coded_unit (x : Point 3 n) (k : m ≤ volumeN n) (σ : State n) :
    coded x m σ ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨coded_nn ..,?_⟩
  unfold coded
  split
  · rw [← sq_abs,abs_div,abs_of_pos (V_pos n)]
    exact pow_le_one₀ (by have := V_pos n; positivity)
      (div_le_one_of_le₀ ((pay_le (decode_unit n (step_pos n)) σ x m).trans
        (Nat.cast_le.mpr k)) (V_pos n).le)
  exact zero_le_one

theorem code_actual (z : peak s n 0 ω ≤ rangeStep n) (x : Point 3 n) (m : ℕ) :
    normalizer n * coded x m (physical s n ω) = siteTerm s n (m-1) m x.val ω := by
  rw [coded,long_physical,siteTerm]
  split
  · have u := step_pos n
    have v := V_pos n
    rw [read_paid (step_short n) z,normalizer,timeSq,← mul_pow]
    field_simp
  exact mul_zero _

theorem between_actual (s : ℝ) (ω : Ω) (x : Point 3 n) (a M : ℕ) :
    between x a M (physical s n ω) ↔ a < life s n x.val ω ∧ life s n x.val ω ≤ M := by
  have u (j) : j < (orbitIn univ (physical s n ω) x).card ↔ j < life s n x.val ω := by
    rw [← long_iff (physical s n ω).injective (fun _ _ => mem_univ _) (mem_univ x),
      long_physical,Pin.duration s n ω x.property]
  exact and_congr (u a) (not_lt.symm.trans ((not_congr (u M)).trans not_lt))

end Gap.Wind

end PD3
