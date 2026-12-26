module

public import PD3.PinnedConclusion
public import PD3.RestrictedInt

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace SmallCycles
open Gap.Wind
variable {s K a : ℝ} {M : ℕ → ℕ} {n t k : ℕ}

theorem ratio (h : Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0))
    (mass : MassLimit s) (ht : 0 < theta 3 s) :
    Tendsto (fun n => (M n:ℝ)/Nm s n) atTop (𝓝 0) := by
  have e := h.div mass ht.ne'
  rw [zero_div] at e
  exact e.congr' (Eventually.of_forall fun n => div_div_div_cancel_right₀ (V_pos n).ne' _ _)

theorem disjoint_bound (h : (t:ℝ)/Nm s n < a) (b : ℝ) (ω : Ω) :
    shortEnergy s n t ω + window s a b n ω ≤ Phi s n ω := by
  unfold shortEnergy window Phi
  rw [← sum_union]
  · exact sum_le_sum_of_subset_of_nonneg
      (union_subset (filter_subset _ _) (filter_subset _ _)) fun _ _ _ => energy_nonneg ..
  · refine Finset.disjoint_left.mpr fun C hc hw => ?_
    have e : (C.card:ℝ) ≤ t := by exact_mod_cast (mem_filter.mp hc).2
    exact (not_le.mpr ((div_le_div_of_nonneg_right e (Nm_pos s n).le).trans_lt h))
      (mem_filter.mp hw).2.1

theorem mean (hs : 0 < s) (c : Conclusions s K)
    (h : Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, shortEnergy s n (M n) ω ∂law 3 s) atTop (𝓝 0) := by
  obtain ⟨_,phys,_,_,w,_,mass,f⟩ := c
  have hk := phys.2.1
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let a := min (1/3:ℝ) ((ε/2)/K)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/3 := min_le_left ..
  have e : a * K ≤ ε/2 := (le_div_iff₀ hk).mp (min_le_right ..)
  have B := w.2.2.2.1.sub (f a (1-a) ha (by linarith) (by linarith))
  have u : K/2 - K * windowFactor a (1-a) < ε := by
    unfold windowFactor
    linarith
  filter_upwards [B.eventually (gt_mem_nhds u),
    (ratio h mass phys.1).eventually (gt_mem_nhds ha)] with n hn hr
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (short_nn s n (M n)))]
  apply lt_of_le_of_lt _ hn
  have i := short_int hs n (M n)
  have j := window_integrable hs a (1-a) n
  apply le_sub_iff_add_le.mpr
  rw [← integral_add i j]
  exact integral_mono (i.add j) (Phi_integrable hs n) (disjoint_bound hr (1-a))

theorem short_le (s : ℝ) (n t : ℕ) (ω : Ω) :
    shortEnergy s n t ω ≤ Phi s n ω :=
  part_le_Phi s n ω (fun C => C.card ≤ t)

theorem mixed_int (hs : 0 < s) (n t : ℕ) :
    Integrable (fun ω => shortEnergy s n t ω * Phi s n ω) (law 3 s) := by
  apply (Phi_moments hs n 2).mono'
    ((short_int hs n t).aestronglyMeasurable.mul (Phi_integrable hs n).aestronglyMeasurable)
  filter_upwards with ω
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (short_nn ..) (Phi_nonneg ..)),pow_two]
  exact mul_le_mul_of_nonneg_right (short_le ..) (Phi_nonneg ..)

theorem mixed_le (hs : 0 < s) (n t : ℕ) {R : ℝ} (hr : 0 < R) :
    (∫ ω, shortEnergy s n t ω * Phi s n ω ∂law 3 s) ≤
      R * (∫ ω, shortEnergy s n t ω ∂law 3 s) +
        ∫ ω in {ω | R < Phi s n ω}, Phi s n ω ^ 2 ∂law 3 s := by
  have hm : MeasurableSet {ω | R < Phi s n ω} :=
    measurableSet_lt measurable_const (measurable_Phi s n)
  have i := (short_int hs n t).const_mul R
  have j := (Phi_moments hs n 2).indicator hm
  rw [←integral_indicator hm, ←integral_const_mul, ← integral_add i j]
  refine integral_mono (mixed_int hs n t) (i.add j) fun ω => ?_
  by_cases e : R < Phi s n ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | R < Phi s n ω} from e),pow_two]
    exact (mul_le_mul_of_nonneg_right (short_le ..) (Phi_nonneg ..)).trans
      (le_add_of_nonneg_left (mul_nonneg hr.le (short_nn ..)))
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | R < Phi s n ω} from e),add_zero,mul_comm R]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt e) (short_nn ..)

theorem mixed (hs : 0 < s) (c : Conclusions s K)
    (h : Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, shortEnergy s n (M n) ω * Phi s n ω ∂law 3 s)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨R,hr,hR⟩ := c.2.2.2.2.1.2.1 (ε/2) (half_pos he)
  have l := (mean hs c h).const_mul R
  rw [mul_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds (half_pos he))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ =>
    mul_nonneg (short_nn ..) (Phi_nonneg ..))]
  exact (mixed_le hs n (M n) hr).trans_lt ((add_lt_add hn (hR n)).trans_eq (add_halves ε))

theorem square (hs : 0 < s) (c : Conclusions s K)
    (h : Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, shortEnergy s n (M n) ω ^ 2 ∂law 3 s) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (mixed hs c h)
    (fun n => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
  have i : Integrable (fun ω => shortEnergy s n (M n) ω ^ 2) (law 3 s) :=
    part_moments hs n 2 (fun C => C.card ≤ M n)
  refine integral_mono i (mixed_int hs n (M n)) fun ω => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (short_le ..) (short_nn ..)

end SmallCycles

end PD3
