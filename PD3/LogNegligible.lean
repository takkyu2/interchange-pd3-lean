module

public import PD3.SnapEnergy
public import PD3.TailMixed
public import PD3.HighScatter

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s : ℝ} {n r : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {W : Finset I → ℕ → ℝ}

/-- A sequence remains negligible after multiplication by any polylogarithmic factor. -/
def LogNegligible (f : ℕ → ℝ) :=
  ∀ u : ℕ → ℝ, Polylog u → Tendsto (fun n => u n * f n) atTop (𝓝 0)

namespace LogNegligible
variable {f g : ℕ → ℝ}

theorem power (h : PowerDecay f) : LogNegligible f :=
  fun _ u => (h.prod u).limit

theorem limit (h : LogNegligible f) : Tendsto f atTop (𝓝 0) := by
  simpa only [one_mul] using h _ (slow_const 1)

theorem add (h : LogNegligible f) (t : LogNegligible g) :
    LogNegligible (fun n => f n + g n) := by
  intro u p
  simpa only [mul_add,zero_add] using (h u p).add (t u p)

theorem sub (h : LogNegligible f) (t : LogNegligible g) :
    LogNegligible (fun n => f n - g n) := by
  intro u p
  simpa only [mul_sub,sub_zero] using (h u p).sub (t u p)

theorem mul (h : LogNegligible f) (t : Polylog g) :
    LogNegligible (fun n => g n * f n) := by
  intro u p
  simpa only [mul_assoc] using h _ (p.mul t)

theorem mul_right (h : LogNegligible f) (t : Polylog g) :
    LogNegligible (fun n => f n * g n) := by
  simp_rw [mul_comm (f _)]
  exact h.mul t

theorem dominated (h : LogNegligible f) (p : ∀ᶠ n in atTop, |g n| ≤ f n) :
    LogNegligible g := by
  intro u t
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h _ t.abs)
  filter_upwards [p] with n b
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left b (abs_nonneg _)

theorem abs (h : LogNegligible f) : LogNegligible (fun n => |f n|) := by
  intro u t
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs,abs_mul,abs_abs,abs_zero] using (h u t).abs

theorem congr (h : LogNegligible f) (p : ∀ᶠ n in atTop, f n = g n) :
    LogNegligible g :=
  fun u t => (h u t).congr' (p.mono fun _ d => by rw [d])

theorem of_sq (h : LogNegligible (fun n => f n ^ 2)) : LogNegligible f := by
  intro u t
  have a := (h _ (t.pow 2)).sqrt
  simp only [← mul_pow,Real.sqrt_sq_eq_abs,Real.sqrt_zero] at a
  simpa only [tendsto_zero_iff_norm_tendsto_zero,Real.norm_eq_abs,abs_abs] using a

end LogNegligible

theorem winding_slow :
    ∀ᶠ s : ℝ in atTop, ∀ j : ℕ, Polylog (fun n => ∫ ω, Phi s n ω^j ∂law 3 s) := by
  filter_upwards [winding_moments] with s h
  rintro (_|j)
  · simpa using slow_const 1
  obtain ⟨k,e⟩ := h j
  refine ⟨k,?_⟩
  filter_upwards [e,logSide_top.eventually (eventually_ge_atTop 2)] with n t v
  rw [abs_of_nonneg (integral_nonneg fun _ => pow_nonneg (Phi_nonneg ..) _)]
  exact ⟨v,t⟩

def admissible (k : ℕ) (R : ℕ → ℕ) := 0 < k ∧ ∀ᶠ n in atTop,
    side n ^ 2 ≤ R n ∧ (2*R n)^k * side n ≤ volumeN n^k

def failure (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :=
  (batch I (Point 3 n)).prob (fun x => defect (physical s n ω) x r)

theorem failure_range (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :
    failure I s n r ω ∈ Set.Icc (0:ℝ) 1 := Law.prob_mem ..

theorem failure_int (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) :
    Integrable (failure I s n r) (law 3 s) :=
  state_integrable s n fun σ => (batch I (Point 3 n)).prob (fun x => defect σ x r)

theorem failure_decay :
    ∀ᶠ s : ℝ in atTop, ∀ (k : ℕ) (R : ℕ → ℕ), admissible k R →
    ∀ m : ℕ → ℕ, Polylog (fun n => (m n:ℝ)) →
    PowerDecay (fun n => ∫ ω, failure (Fin (m n)) s n (R n) ω ∂law 3 s) := by
  filter_upwards [band_decay] with s h
  rintro k R ⟨p,t⟩ m u
  have y := t.mono (fun _ d => d.2)
  have c := h k p R (t.mono fun n e => by
    refine le_trans ?_ e.1
    rw [_root_.sq]
    exact Nat.mul_le_mul_right _ (by unfold side; omega)) y
  refine ((((ratio_small p y).add volume_small).prod (u.pow 2)).add (c.prod u)).mono ?_
  filter_upwards with n
  rw [abs_of_nonneg (integral_nonneg fun _ => (failure_range ..).1)]
  have b := lossRate_le (Fin (m n)) (spatialLaw s n) (R n)
  rw [lossRate,shortage,Fintype.card_fin,vol_eq,add_div] at b
  unfold Law.prob at b
  rw [Law.swap,spatial_E] at b
  exact b

end Marks

end PD3
