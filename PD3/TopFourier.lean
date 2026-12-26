module

public import PD3.TopScore

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real Stein Marks Blocks VectorOrder Gap Gap.Wind
variable {θ K c s : ℝ} {v w : R3} {k n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {ρ : Equiv.Perm I} {b : I → R3}


theorem linear_avg {f g u a d : Test I} (s : ℝ) (n r : ℕ)
    (ff : VectorOrder.Small f 1) (gg : VectorOrder.Small g 1)
    (uu : VectorOrder.Small u 2) (aa : VectorOrder.Small a 2)
    (dd : VectorOrder.Small d 2)
    (h : ∀ S ρ x b, f S ρ x b - g S ρ x b = (u S ρ x b - a S ρ x b - d S ρ x b)/4) :
    avg s n r f - avg s n r g =
      (avg s n r u - avg s n r a - avg s n r d)/4 := by
  have eq (ω : Ω) : xRead s n r f ω - xRead s n r g ω =
      (xRead s n r u ω - xRead s n r a ω - xRead s n r d ω)/4 := by
    unfold xRead
    rw [← Law.sub]
    simp only [h,div_eq_mul_inv,Law.mul_const,Law.sub]
  have p := xRead_int uu s n r
  have q := xRead_int aa s n r
  have t : Integrable (fun ω => xRead s n r u ω - xRead s n r a ω) (law 3 s) := p.sub q
  unfold avg
  rw [← integral_sub (xRead_int ff s n r) (xRead_int gg s n r)]
  simp_rw [eq]
  rw [integral_div,integral_sub t (xRead_int dd s n r),integral_sub p q]

theorem contrast_avg (s θ c : ℝ) (v : R3) (n r : ℕ) :
    avg s n r (contrastTest (I := I) θ c v) - avg s n r (phaseLoss (I := I) θ c v) =
      (avg s n r (Blocks.discrepancy (I := I) (tone (boost v)) (fun _ => 0)) -
        avg s n r (Blocks.discrepancy (I := I) (tone v) (tuning θ c)) -
        avg s n r (Blocks.discrepancy (I := I) (tone v) (fun p => -tuning θ c p))) / 4 :=
  linear_avg s n r (test_small θ c v) (phaseLoss_small θ c v) (discrepancy_small _ _)
    (discrepancy_small _ _) (discrepancy_small _ _) (top_difference θ c v)

theorem contrast_negligible (h : EmpiricalLaw s R) (θ c : ℝ) (v : R3) :
    ∀ᶠ q : ℕ in atTop, Tendsto (fun n =>
      avg s n (R n) (contrastTest (I := Fin (logRank q n)) θ c v) -
      avg s n (R n) (phaseLoss (I := Fin (logRank q n)) θ c v)) atTop (𝓝 0) := by
  filter_upwards [(h _ (tone (boost v)) (fun _ => 0)).limit,
    (h _ (tone v) (tuning θ c)).limit,(h _ (tone v) (fun p => -tuning θ c p)).limit] with q a b d
  simp_rw [contrast_avg]
  simpa only [sub_zero,zero_div] using ((a.sub b).sub d).div_const 4


def visible (s c : ℝ) (v : R3) (n : ℕ) (ω : Ω) :=
  contrast (shrink (theta 3 s) c (share s n ω 0)) (scalar v (terminal s n ω 0))

theorem visible_int (s c : ℝ) (v : R3) (n : ℕ) :
    Integrable (visible s c v n) (law 3 s) := by
  have a : Measurable (visible s c v n) := by
    have m := (shrink_cont (theta 3 s) c).measurable.comp (share_meas s n 0)
    have h := terminal_meas s n 0
    unfold visible contrast scalar
    have b : Measurable (fun ω => shrink (theta 3 s) c (share s n ω 0)) := m
    fun_prop
  exact (integrable_const (1:ℝ)).mono' a.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [norm_eq_abs,visible]; exact contrast_norm (damp_range _) _)

theorem first_disp {y : I → Point 3 n} {η : ℝ}
    (d : resolved s n r 1 η ω y) (v : R3) :
    height v (liveSet s n ω r y) (Marks.order (physical s n ω) y) (xVector s n ω y) =
      scalar v (terminal s n ω 0) := by
  rw [height,d.true_total,Fin.sum_univ_one]; rfl

theorem visible_close [Nonempty I] (p : 0 < theta 3 s) {η : ℝ}
    (h : 0 < η) (e : (r:ℝ)/V n ≤ η) (c : ℝ) (v : R3) :
    |(∫ ω, visible s c v n ω ∂law 3 s) -
      avg s n r (contrastTest (I := I) (theta 3 s) c v)| ≤
      2 * (∫ ω, Separation.crowd s 1 η n ω ∂law 3 s) +
      (|c| / theta 3 s + 2/min 1 η) * (∫ ω, Marks.budget I s n r ω ∂law 3 s) + 0 := by
  refine resolve_view (k := 1) h e (by positivity) (visible_int s c v n)
    (fun _ => contrast_norm (damp_range _) _) (test_small _ _ _) ?_
  intro ω y d
  rw [view,contrastTest,first_disp d,visible]
  refine (matching_lip p c _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [abs_sub_comm]
  exact d.fractions_close 0



theorem visible_limit (p : 0 < theta 3 s) (h : Ranked s) (u : admissible m R)
    (B : BatchSmall (fun q => budgetAvg s R (logRank q))) (c : ℝ) (v : R3) :
    ∀ᶠ q in atTop, Tendsto (fun n => (∫ ω, visible s c v n ω ∂law 3 s) -
      avg s n (R n) (contrastTest (I := Fin (logRank q n)) (theta 3 s) c v)) atTop (𝓝 0) := by
  filter_upwards [B.limit] with q b
  refine resolve_zero (U := fun _ => |c|/theta 3 s) (W := fun _ => 0) h p u b
    (by simpa only [mul_zero] using b.const_mul (|c|/theta 3 s)) tendsto_const_nhds 1 ?_
  intro η e
  filter_upwards [logRank_pos q] with n a t
  let _ : Nonempty (Fin (logRank q n)) := ⟨⟨0,a⟩⟩
  exact visible_close (I := Fin (logRank q n)) p e t c v

theorem visible_loss (p : 0 < theta 3 s) (h : Ranked s) (u : admissible m R)
    (B : BatchSmall (fun q => budgetAvg s R (logRank q))) (g : EmpiricalLaw s R)
    (c : ℝ) (v : R3) :
    ∀ᶠ q in atTop, Tendsto (fun n => (∫ ω, visible s c v n ω ∂law 3 s) -
      avg s n (R n) (phaseLoss (I := Fin (logRank q n)) (theta 3 s) c v)) atTop (𝓝 0) := by
  filter_upwards [visible_limit p h u B c v,contrast_negligible g (theta 3 s) c v]
    with q x y
  simpa only [sub_add_sub_cancel,zero_add] using x.add y


end Detect

end PD3
