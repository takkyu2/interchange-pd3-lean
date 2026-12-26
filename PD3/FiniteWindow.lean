module

public import PD3.QuietScale

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s d C A η Q : ℝ} {n r m k M : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] {y : I → Point 3 n} {ω : Ω}

/- Use both signs of the same weight. All choices of logarithmic
cutoffs are made after fixing the time, before sending n to infinity. -/
set_option maxHeartbeats 700000 in
theorem tilt_negligible :
    ∀ᶠ s : ℝ in atTop, LogNegligible (tiltCost s) := by
  obtain ⟨s₀,_,t⟩ := three_dimensions
  filter_upwards [physical_shuffle,choose_short,debit_paid,mass_limit,eventually_ge_atTop s₀,
    eventually_gt_atTop 0,rent_small,crest_slow_all,failure_decay] with s x c d v hs' hs w g f
  obtain ⟨R,k,y,t',sh⟩ := x
  have z : admissible k R := ⟨y,t'⟩
  obtain ⟨η,p,y⟩ := exists_between (t s hs').2.2.1
  unfold MassLimit at v
  have cut : ∀ᶠ n in atTop, η ≤ Nm s n / V n := v.eventually (le_mem_nhds y)
  intro u up
  let U (n : ℕ) := |u n|
  let A n := balanceCut s n (U n)
  have a : Polylog A := balanceCut_small up.abs w
  have e := up.abs.mul ((slow_const 1).add (a.pow 3))
  obtain ⟨Q,M,q,good,l⟩ := c _ e k R z
  obtain ⟨m,b,mp,j⟩ := d k R z _ (e.mul (rate_slow q (slow_const 6) η))
  let C n := trim s n (m n) (U n)
  have cp : Polylog C := trim_small mp up.abs (g 2)
  have u₀ := (mp.pow 2).mul (cp.pow 2)
  have u₁ := (u₀.mul mp).add ((mp.pow 2).mul ((slow_const 2).mul cp))
  obtain ⟨E,dec,bound⟩ := sh m _ _ mp u₀ u₁
  have b₀ : Polylog (fun n => mismatch (m n) (A n) (C n)) :=
    a.add (((slow_const 2).mul (mp.pow 2)).mul (cp.pow 2))
  have err := ((f k R z m mp).prod (up.abs.mul b₀)).limit
  have h := logSide_top.const_div_atTop 1
  have cmp := (((h.add h).add (l.add j)).add err).add (dec.prod up.abs).limit
  simp only [zero_add] at cmp
  let D := 1 / envelope η
  have o : 0 < D := one_div_pos.mpr (by linarith only [envelope_ge p])
  have sides (d : ℝ) (hd : |d| ≤ D) (ε : ℝ) (j : 0 < ε) :
      ∀ᶠ n in atTop, d * (U n * tiltCost s n) < ε := by
    have t := hd.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8)
      (by linarith only [envelope_ge p]))
    filter_upwards [good,cut,logSide_top.eventually (eventually_gt_atTop 0),
      bound,cmp.eventually (gt_mem_nhds j)] with n G v a B y
    have cp' : 0 < C n := cutAt_pos ..
    refine lt_of_le_of_lt (quiet_apply hs p v hd G.1 G.2.1 G.2.2 (b n)
      (abs_nonneg (u n)) a (e := E n) ?_) y
    refine B (by positivity) (by positivity) _ (Fintype.card_fin _) _ ?_ ?_
    · simpa only [Fintype.card_fin] using quiet_bounded (I := Fin (m n)) t cp'.le
    simpa only [Fintype.card_fin] using quiet_regular (I := Fin (m n)) t cp'.le
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [sides D (abs_of_pos o).le (D*ε) (by positivity),
    sides (-D) (by rw [abs_neg,abs_of_pos o]) (D*ε) (by positivity)] with n a b
  rw [Real.dist_eq,sub_zero,abs_mul,← abs_of_nonneg (abs_nonneg (u n)),← abs_mul,abs_lt]
  change -ε < U n * _ ∧ U n * _ < ε
  constructor <;> apply (mul_lt_mul_iff_right₀ o).mp <;> linarith only [a,b]

theorem window_negligible :
    ∀ᶠ s : ℝ in atTop, ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      LogNegligible (windowError s a b) := by
  filter_upwards [affine_window,tilt_negligible] with s f t
  intro a b x y z
  simpa only [sub_add_cancel] using (f a b x y z).add (t.mul_right (slow_const (skew a b)))

end Marks

/-- Exact finite-volume normalization of every fixed interior window, with no convergence
assumption on the coefficient or the Gaussian endpoints. -/
theorem finite_window_all :
    ∀ᶠ s : ℝ in atTop, FiniteWindow s := by
  filter_upwards [Marks.window_negligible] with s f a b x y z
  exact (f a b x y.le z).limit


end PD3
