module

public import PD3.TiltPrice

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real Stein Marks Blocks VectorOrder Gap Gap.Wind
variable {θ K c s : ℝ} {v w : R3} {k n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {ρ : Equiv.Perm I} {b : I → R3}


open Separation
variable {η : ℝ} {y : I → Point 3 n}


theorem tilt_integral [Nonempty I] (a : 0 < η) (b : (r:ℝ)/V n ≤ η)
    (t : 0 < theta 3 s) (h : 0 ≤ K) (v : R3) :
    |∫ ω, weighted I s K n r v ω ∂law 3 s| ≤
      2 * (∫ ω, crowd s 1 η n ω ∂law 3 s) +
      (sensitivity (theta 3 s) (strength K v) + 2/min 1 η) *
        (∫ ω, Marks.budget I s n r ω ∂law 3 s) +
      (sensitivity (theta 3 s) (strength K v) * |theta 3 s - Nm s n / V n| +
        detectCost (strength K v) * avg s n r
        (diffTest (I := I) (theta 3 s) (strength K v) v)) := by
  let c := strength K v
  let A := sensitivity (theta 3 s) c
  let δ := |theta 3 s - Nm s n / V n|
  let f := diffTest (I := I) (theta 3 s) c v
  let w (ω : Ω) (y : I → Point 3 n) := A * δ + detectCost c * view s n r f ω y
  have g (ω : Ω) (y : I → Point 3 n) : |tilt s K n r v ω y| ≤ 2 := by
    have m : topWeight s n ω ∈ Set.Icc (0:ℝ) 1 := spread_bounds ..
    rw [tilt,abs_mul,abs_of_nonneg m.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) m.2).trans
      ((gauge_small K v v _ _ _ _).trans (by norm_num))
  have d : 0 ≤ A := (sensitivity_pos t (strength_nn h v)).le
  have e (ω : Ω) (y : I → Point 3 n) : 0 ≤ w ω y :=
    add_nonneg (mul_nonneg d (abs_nonneg _)) (mul_nonneg (detect_pos _).le (abs_nonneg _))
  have i : drawMean I n (tilt s K n r v) = weighted I s K n r v := by
    funext ω; rw [drawMean]; unfold tilt; rw [Law.const_mul]; rfl
  have j : drawMean I n w = fun ω => A*δ + detectCost c * xRead s n r f ω := by
    funext ω; simp only [drawMean,w,Law.add,Law.const,Law.const_mul]; rfl
  have u : Integrable (fun ω => detectCost c * xRead s n r f ω) (law 3 s) :=
    (xRead_int (diff_small _ _ _) s n r).const_mul _
  have z := resolve_integral (k := 1) (s := s) a b d g e
    (fun _ _ p => tilt_price p t h v)
    (by rw [i]; exact weighted_int s K n r v)
    (by rw [j]; exact (integrable_const _).add u)
  rw [i,j,integral_add (integrable_const _) u,integral_const,probReal_univ,one_smul,
    integral_const_mul] at z
  exact z

theorem weighted_limit (p : 0 < theta 3 s) (h : Ranked s) (m₀ : MassLimit s)
    (u : admissible m R) (B : BatchSmall (fun q => budgetAvg s R (logRank q)))
    (g : EmpiricalLaw s R) (hk : 0 ≤ K) (e : Match s K v) :
    ∀ᶠ q : ℕ in atTop, Tendsto (fun n =>
      ∫ ω, weighted (Fin (logRank q n)) s K n (R n) v ω ∂law 3 s)
      atTop (𝓝 0) := by
  let A := sensitivity (theta 3 s) (strength K v)
  unfold MassLimit at m₀
  filter_upwards [diff_limit p h u B g e,B.limit] with q l b
  have a := b.const_mul A
  have t := (((tendsto_const_nhds (x := theta 3 s)).sub m₀).abs.const_mul A).add
    (l.const_mul (detectCost (strength K v)))
  simp only [sub_self,abs_zero,mul_zero,add_zero] at a t
  refine resolve_zero (U := fun _ => A) h p u b a t 1 ?_
  intro η d
  filter_upwards [logRank_pos q] with n nn
  let _ : Nonempty (Fin (logRank q n)) := ⟨⟨0,nn⟩⟩
  exact fun j => tilt_integral d j p hk v


theorem untilt (s K : ℝ) (n r j : ℕ) (v : R3) :
    avg s n r (gauge (I := I) K v v) ≤
      (∫ ω, blind j (topWeight s n ω) ∂law 3 s) +
      ((j:ℝ)+1) * ∫ ω, weighted I s K n r v ω ∂law 3 s := by
  have t : Integrable (fun ω => blind j (topWeight s n ω)) (law 3 s) := by
    have m : Measurable (fun ω => blind j (topWeight s n ω)) := by
      have := weight_meas s n
      unfold blind
      fun_prop
    refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have a := blind_bounds j (show 0 ≤ topWeight s n ω from (spread_bounds ..).1)
    rw [norm_eq_abs,abs_of_nonneg a.1]; exact a.2
  have u := (weighted_int (I := I) s K n r v).const_mul ((j:ℝ)+1)
  rw [← integral_const_mul,← integral_add t u]
  exact integral_mono (xRead_int (gauge_small K v v) s n r) (t.add u)
    fun ω => mask_le j (topWeight s n ω) (gauge_read_unit s K n r v v ω)

theorem Match.detect (e : Match s K v) (p : 0 < theta 3 s) (h : Ranked s) (m₀ : MassLimit s)
    (u : admissible m R) (B : BatchSmall (fun q => budgetAvg s R (logRank q)))
    (g : EmpiricalLaw s R) (hk : 0 ≤ K) : Calibrated s K R v v := by
  filter_upwards [weighted_limit p h m₀ u B g hk e] with q t
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j,z⟩ := shadow_small p h (half_pos hε)
  have a := t.const_mul ((j:ℝ)+1)
  rw [mul_zero] at a
  filter_upwards [z,a.eventually (gt_mem_nhds (half_pos hε))] with n d l
  have nn : 0 ≤ avg s n (R n) (gauge (I := Fin (logRank q n)) K v v) :=
    integral_nonneg fun ω => (gauge_read_unit s K n (R n) v v ω).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  exact (untilt s K n (R n) j v).trans_lt ((add_lt_add d l).trans_eq (add_halves _))


end Detect

end PD3
