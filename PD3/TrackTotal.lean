module

public import PD3.LineWeight

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind
variable {s d η : ℝ} {k j n r m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem slope_finite (hs : 0 < s) (p : 0 < η) (o : η ≤ Nm s n / V n)
    (h : |d| ≤ 1 / envelope η) {Q : ℝ} (q : 0 < Q) {M : ℕ}
    (v : r ≤ M) (z : V n/Q < M+1) (b : 0 < m) :
    d * (tiltCost s n - markTotal s n r m) ≤
      (∫ ω, shortEnergy s n M ω ∂law 3 s) + chargeRate Q 6 η *
      (∫ ω, debit (Fin m) s n r ω ∂law 3 s) -
        ((∫ ω, mixAt s n r (byCard (I := Fin m) (lineWeight d)) ω ∂law 3 s) -
        ∫ ω, snapAt s n r (byCard (I := Fin m) (lineWeight d)) ω ∂law 3 s) := by
  have : Nonempty (Fin m) := ⟨⟨0,b⟩⟩
  have i := weighted_mean (Fin m) hs p o (by norm_num) q v z le_rfl (slope_upper p h)
  have e := slope_mean hs n d
  unfold expected at e
  simp only [mixAt_line,integral_const_mul,markTotal]
  linarith only [i,e]

/-- The remaining scalar can be compared to an honest second moment,
with the sample size chosen according to the desired precision. -/
def TracksTotal (s : ℝ) (R : ℕ → ℕ) (u : ℕ → ℝ) (m : ℕ → ℕ) :=
  Tendsto (fun n => u n * (tiltCost s n - markTotal s n (R n) (m n))) atTop (𝓝 0)

theorem track_total :
    ∀ᶠ s : ℝ in atTop, ∃ (k : ℕ) (R : ℕ → ℕ), admissible k R ∧
      ∀ u, Polylog u → ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧
        Polylog (fun n => (m n:ℝ)) ∧ TracksTotal s R u m := by
  obtain ⟨s₀,_,t⟩ := three_dimensions
  filter_upwards [snap_mix,choose_short,debit_paid,mass_limit,eventually_ge_atTop s₀,
    eventually_gt_atTop 0] with s x c d v hs' hs
  obtain ⟨R,k,z,mix⟩ := x
  obtain ⟨η,p,y⟩ := exists_between (t s hs').2.2.1
  unfold MassLimit at v
  have cut : ∀ᶠ n in atTop, η ≤ Nm s n / V n := v.eventually (le_mem_nhds y)
  refine ⟨k,R,z,?_⟩
  intro u up
  obtain ⟨Q,M,r,good,l⟩ := c _ up.abs k R z
  obtain ⟨m,a,g,j⟩ := d k R z _ (up.abs.mul (rate_slow r (slow_const 6) η))
  refine ⟨m,a,g,?_⟩
  let C := 1 / envelope η
  have o : 0 < C := one_div_pos.mpr (by linarith only [envelope_ge p])
  have sides (b : ℝ) (h : |b| ≤ C) (ε : ℝ) (e : 0 < ε) :
      ∀ᶠ n in atTop, b * (|u n| * (tiltCost s n - markTotal s n (R n) (m n))) < ε := by
    have w := mix m g (fun n => byCard (lineWeight b)) (fun n S =>
      (slope_upper p h).2.1 S.card) _ up.abs
    have cmp := (l.add j).sub w
    rw [add_zero,sub_zero] at cmp
    filter_upwards [good,cut,cmp.eventually (gt_mem_nhds e)] with n G V E
    have B := mul_le_mul_of_nonneg_left (slope_finite hs p V h G.1 G.2.1 G.2.2 (a n))
      (abs_nonneg (u n))
    linarith only [E,B]
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [sides C (abs_of_pos o).le (C*ε) (by positivity),
    sides (-C) (by rw [abs_neg,abs_of_pos o]) (C*ε) (by positivity)] with n A B
  rw [Real.dist_eq,sub_zero,abs_mul,← abs_of_nonneg (abs_nonneg (u n)),← abs_mul,abs_lt]
  constructor <;> apply (mul_lt_mul_iff_right₀ o).mp <;> linarith only [A,B]

theorem tilt_nonnegative :
    ∀ᶠ s : ℝ in atTop, LogNegligible (fun n => max 0 (-tiltCost s n)) := by
  filter_upwards [track_total] with s h
  obtain ⟨k,R,_,l⟩ := h
  intro u y
  obtain ⟨m,_,_,t⟩ := l u y
  unfold TracksTotal at t
  rw [tendsto_zero_iff_norm_tendsto_zero] at t ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg (le_max_left 0 (-tiltCost s n))]
  exact mul_le_mul_of_nonneg_left (max_le (abs_nonneg _)
    (by linarith only [markTotal_nonneg s n (R n) (m n),
      neg_le_abs (tiltCost s n - markTotal s n (R n) (m n))])) (abs_nonneg _)

theorem finite_window_mark :
    ∀ᶠ s : ℝ in atTop, ∃ (k : ℕ) (R m : ℕ → ℕ), admissible k R ∧
      (∀ n, 0 < m n) ∧ Polylog (fun n => (m n:ℝ)) ∧
      Tendsto (fun n => tiltCost s n - markTotal s n (R n) (m n)) atTop (𝓝 0) ∧
      (FiniteWindow s ↔ Tendsto (fun n => markTotal s n (R n) (m n)) atTop (𝓝 0)) := by
  filter_upwards [track_total,finite_window_iff] with s h y
  obtain ⟨k,R,z,l⟩ := h
  obtain ⟨m,a,g,t⟩ := l _ (slow_const 1)
  simp only [TracksTotal,one_mul] at t
  refine ⟨k,R,m,z,a,g,t,y.trans ⟨fun v => ?_,fun v => ?_⟩⟩
  · simpa only [sub_sub_cancel,sub_zero] using v.sub t
  simpa only [sub_add_cancel,add_zero] using t.add v

end Marks

end PD3
