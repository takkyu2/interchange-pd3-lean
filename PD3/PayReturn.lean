module

public import PD3.CodedMean

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin TraceArc Pulse MarkedCurrent
variable {s c e : ℝ} {n m a M i : ℕ} {x : Point 3 n} {ω : Ω}

def termPrice (s : ℝ) (n : ℕ) (c e y : ℝ) :=
  4*(c*(32*y + ∫ ω, spill s n ω ∂law 3 s) + normalizer n * e) +
    ∫ ω, spill s n ω ∂law 3 s

theorem pay_test (hs : 0 < s) (p : 0 ≤ c) (q : 0 ≤ e) (h : ReturnTest s n a M c e)
    {y : ℝ} (v : ∀ t : ℕ, t ≤ volumeN n → arcMoment s n t ≤ 32*t*y) :
    effective s n a M (termPrice s n c e y) := by
  intro m a₀ b x hx
  let z : Point 3 n := ⟨x,hx⟩
  have i := clipped_mean hs z a M b
  have j := h z m _ (coded_initial z m) (coded_unit z b)
  have g := coded_mean hs z b
  have u : 1 ≤ (m:ℝ) := by exact_mod_cast a₀
  have l : 0 ≤ normalizer n := sq_nonneg _
  have r := mul_le_mul_of_nonneg_left j l
  have w : 0 ≤ ∫ ω, spill s n ω ∂law 3 s := integral_nonneg (spill_nn s n)
  unfold termPrice
  linarith only [i,r,mul_le_mul_of_nonneg_left g p,mul_le_mul_of_nonneg_left (v m b) p,
    mul_le_mul_of_nonneg_right u w,mul_le_mul_of_nonneg_right u (mul_nonneg p w),
    mul_le_mul_of_nonneg_right u (mul_nonneg l q)]

theorem term_decay (hs : 0 < s) {c e : ℕ → ℝ} (p : PowerDecay c) (q : Rapid e) (k : ℕ) :
    PowerDecay (fun n => termPrice s n (c n) (e n) (logSide n ^ k)) := by
  have w := spill_small hs
  have d : Polylog (fun n => ∫ ω, spill s n ω ∂law 3 s) := by
    have u := w.limit.abs
    rw [abs_zero] at u
    exact (slow_const 1).mono (u.eventually (ge_mem_nhds zero_lt_one))
  have g := p.prod (((slow_const 32).mul (slow_log.pow k)).add d)
  have j := ((g.add (q.prod norm_mod).power).prod (slow_const 4)).add w
  unfold termPrice
  simp_rw [mul_comm (c _)]
  exact j

end Gap.Wind

end PD3
