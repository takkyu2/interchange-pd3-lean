module

public import PD3.BatchQuadPower

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s C A H B : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}
  {W : Finset I → ℕ → ℝ}
variable {x : I → Point 3 n}

variable (I) in
theorem failure_spend (hs : 0 < s) (n r : ℕ) :
    Integrable (fun ω => crest s n ω * failure I s n r ω) (law 3 s) ∧
    (∫ ω, crest s n ω * failure I s n r ω ∂law 3 s)^2 ≤
      (∫ ω, crest s n ω^2 ∂law 3 s) * ∫ ω, failure I s n r ω ∂law 3 s := by
  have a := crest_int hs n
  have b := failure_int I s n r
  have i : Integrable (fun ω => crest s n ω * failure I s n r ω) (law 3 s) :=
    a.mono' (a.aestronglyMeasurable.mul b.aestronglyMeasurable) (ae_of_all _ fun ω => by
      have p := crest_nn s n ω
      obtain ⟨x,y⟩ := failure_range I s n r ω
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p x)]
      exact mul_le_of_le_one_right p y)
  refine ⟨i,TailEstimate.integrated (crest_integrable hs n 2) b i
    (fun _ => sq_nonneg _) (fun _ => (failure_range ..).1) (fun ω => ?_)⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by
    rw [pow_two]; exact mul_le_of_le_one_right (failure_range ..).1 (failure_range ..).2)
    (sq_nonneg _)

variable (I) in
theorem debitPin_int (hs : 0 < s) (n r : ℕ) : Integrable (debitPin I s n r) (law 3 s) := by
  have h : Integrable (shortCrest s n r) (law 3 s) := by
    simpa only [zero_add,pow_one] using short_int_pow hs n r 0
  exact h.add (failure_spend I hs n r).1

theorem debitPin_small :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → ∀ m : ℕ → ℕ,
      Polylog (fun n => (m n:ℝ)) →
        PowerDecay (fun n => ∫ ω, debitPin (Fin (m n)) s n (R n) ω ∂law 3 s) := by
  filter_upwards [short_crest_powers,failure_decay,crest_slow_all,eventually_gt_atTop 0]
    with s h b c hs
  intro k R z m y
  obtain ⟨u,p,t⟩ := h k z.1 0
  refine (p.add ((b k R z m y).prod (c 2)).sqrt).mono ?_
  filter_upwards [t,z.2] with n a v
  have i : Integrable (shortCrest s n (R n)) (law 3 s) := by
    simpa only [zero_add,pow_one] using short_int_pow hs n (R n) 0
  have nn (ω : Ω) : 0 ≤ debitPin (Fin (m n)) s n (R n) ω :=
    add_nonneg (short_bounds ..).1 (mul_nonneg (crest_nn ..) (failure_range ..).1)
  have g := failure_spend (Fin (m n)) hs n (R n)
  rw [abs_of_nonneg (integral_nonneg nn)]
  unfold debitPin
  rw [integral_add i g.1]
  refine add_le_add ?_ (Real.le_sqrt_of_sq_le g.2)
  simpa only [zero_add,pow_one] using a (R n)
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : R n ≤ 2*R n) k)).trans v.2)

theorem pin_diff_mean (hs : 0 < s) (n r m d : ℕ) :
    (sampledPin s n m (d+1) - sampledLive s n r m (d+1))^2 ≤
      ((((d:ℝ)+1)^2 * (m:ℝ)^(2*d+1) * (m:ℝ)) *
        ∫ ω, crest s n ω^(2*d+1) ∂law 3 s) *
          ∫ ω, debitPin (Fin m) s n r ω ∂law 3 s := by
  have a := pinPower_int (Fin m) hs n (d+1)
  have b := livePower_int (Fin m) hs n r (d+1)
  have t := TailEstimate.integrated ((crest_integrable hs n (2*d+1)).const_mul
      (((d:ℝ)+1)^2 * (Fintype.card (Fin m):ℝ)^(2*d+1) * (Fintype.card (Fin m):ℝ)))
    (debitPin_int (Fin m) hs n r) (a.sub b) (fun ω => by have := crest_nn s n ω; positivity)
    (fun _ => add_nonneg (short_bounds ..).1 (mul_nonneg (crest_nn ..) (failure_range ..).1))
    (pin_step (Fin m) s n r d)
  simp only [Fintype.card_fin,Pi.sub_apply,integral_sub a b,integral_const_mul] at t
  exact t

theorem pin_close :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → ∀ m : ℕ → ℕ,
      Polylog (fun n => (m n:ℝ)) → ∀ d : ℕ, PowerDecay (fun n =>
        sampledPin s n (m n) (d+1) - sampledLive s n (R n) (m n) (d+1)) := by
  filter_upwards [debitPin_small,crest_slow_all,eventually_gt_atTop 0] with s a b hs
  intro k R z m q d
  have v := (((slow_const (((d:ℝ)+1)^2)).mul (q.pow (2*d+1))).mul q).mul (b (2*d+1))
  refine ((a k R z m q).prod v).sqrt.mono ?_
  filter_upwards with n
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact pin_diff_mean hs n _ _ d

end Marks

end PD3
