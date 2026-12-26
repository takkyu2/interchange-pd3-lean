module

public import PD3.SampleScale

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse
variable {s : ℝ} {n r m : ℕ} {ω : Ω} {I : Type} [Fintype I] [DecidableEq I]
  {f g : ℕ → ℝ}

def sampleLoss (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :=
  |drift s n r ω| + failure I s n r ω

variable (I) in
theorem loss_int (s : ℝ) (n r j : ℕ) :
    Integrable (fun ω => sampleLoss I s n r ω^j) (law 3 s) :=
  MarkedCurrent.state_integrable s n fun σ => (|population σ r - Nm s n / V n| +
    (batch I (Point 3 n)).prob (fun x => defect σ x r))^j

variable (I) in
theorem loss_nn (s : ℝ) (n r : ℕ) (ω : Ω) : 0 ≤ sampleLoss I s n r ω :=
  add_nonneg (abs_nonneg _) (failure_range ..).1

variable (I) in
theorem loss_product (hs : 0 < s) (n r : ℕ) :
    Integrable (fun ω => Phi s n ω * sampleLoss I s n r ω) (law 3 s) := by
  have a : Integrable (sampleLoss I s n r) (law 3 s) := by
    simpa only [pow_one] using loss_int I s n r 1
  refine ((Phi_moments hs n 2).add (loss_int I s n r 2)).mono'
    ((Phi_integrable hs n).aestronglyMeasurable.mul a.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Phi_nonneg ..) (loss_nn ..)),Pi.add_apply]
  nlinarith [sq_nonneg (Phi s n ω - sampleLoss I s n r ω)]

theorem sampleLoss_power :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → ∀ m : ℕ → ℕ,
      Polylog (fun n => (m n:ℝ)) →
      PowerDecay (fun n => ∫ ω, sampleLoss (Fin (m n)) s n (R n) ω ^ 2 ∂law 3 s) := by
  filter_upwards [drift_power,failure_decay] with s a b
  intro k R z m v
  refine (((a k R z).add (b k R z m v)).prod (slow_const 2)).mono ?_
  filter_upwards with n
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have d := drift_int s n (R n) 2
  simp only [sq_abs] at d
  have f := failure_int (Fin (m n)) s n (R n)
  rw [← integral_add d f,← integral_const_mul]
  refine integral_mono (loss_int _ _ _ _ 2) ((d.add f).const_mul _) fun ω => ?_
  set x := failure (Fin (m n)) s n (R n) ω
  have i : x ∈ Set.Icc (0:ℝ) 1 := failure_range ..
  simp only [sampleLoss]
  nlinarith only [mul_le_of_le_one_left i.1 i.2,
    sq_nonneg (|drift s n (R n) ω| - x),sq_abs (drift s n (R n) ω)]

theorem weighted_loss :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → ∀ m : ℕ → ℕ,
      Polylog (fun n => (m n:ℝ)) →
      PowerDecay (fun n => ∫ ω, Phi s n ω * sampleLoss (Fin (m n)) s n (R n) ω ∂law 3 s) := by
  filter_upwards [sampleLoss_power,winding_slow,eventually_gt_atTop 0] with s t b hs
  intro k R z m p
  refine ((t k R z m p).prod (b 2)).sqrt.mono ?_
  filter_upwards with n
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact TailEstimate.integrated (Phi_moments hs n 2) (loss_int _ _ _ _ _)
    (loss_product _ hs _ _) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => (mul_pow ..).le)

def debit (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :=
  3 * noise (Fintype.card I) * Phi s n ω + Phi s n ω * sampleLoss I s n r ω

variable (I) in
theorem debit_int (hs : 0 < s) (n r : ℕ) :
    Integrable (debit I s n r) (law 3 s) :=
  ((Phi_integrable hs n).const_mul _).add (loss_product I hs n r)

theorem debit_paid :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → ∀ u, Polylog u →
      ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧ Polylog (fun n => (m n:ℝ)) ∧
        Tendsto (fun n => u n * ∫ ω, debit (Fin (m n)) s n (R n) ω ∂law 3 s)
          atTop (𝓝 0) := by
  filter_upwards [weighted_loss,winding_slow,eventually_gt_atTop 0] with s t b hs
  intro k R z u v
  have a := b 1
  simp only [pow_one] at a
  obtain ⟨m,p,g,l⟩ := choose_batch (v.mul a)
  have y := ((t k R z m g).prod v).limit
  refine ⟨m,p,g,?_⟩
  have w := (l.const_mul 3).add y
  rw [mul_zero,zero_add] at w
  refine w.congr (fun n => ?_)
  unfold debit
  rw [integral_add ((Phi_integrable hs n).const_mul _) (loss_product _ hs n _),
    integral_const_mul,Fintype.card_fin]
  ring

end Marks

end PD3
