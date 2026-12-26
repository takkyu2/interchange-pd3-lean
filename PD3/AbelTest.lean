module

public import PD3.Abel

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Real
namespace Abel

variable {u : ℕ → ℝ} {r C : ℝ} {f : ℝ → ℝ}

def test (u : ℕ → ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  (1-r)^2 * ∑' j, u j * r^j * f (r^j)

theorem below : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem ev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo 0 1 :=
  (eventually_mem_nhdsWithin.and (below.eventually (lt_mem_nhds zero_lt_one))).mono
    fun _ h => ⟨h.2,h.1⟩

theorem pow_mem (hr : r ∈ Set.Ioo 0 1) (j : ℕ) : r^j ∈ unitInterval :=
  ⟨pow_nonneg hr.1.le _,pow_le_one₀ hr.1.le hr.2.le⟩

theorem summable_test_aux (hu : ∀ j, |u j| ≤ C * j) (hr : r ∈ Set.Ioo 0 1)
    {M : ℝ} (hf : ∀ x ∈ unitInterval, |f x| ≤ M) :
    Summable (fun j => u j * r^j * f (r^j)) ∧
      |test u f r| ≤ C * M * r := by
  have hr' : ‖r‖ < 1 := by rw [norm_eq_abs,abs_of_pos hr.1]; exact hr.2
  have a := (hasSum_coe_mul_geometric_of_norm_lt_one hr').mul_left (C*M)
  have b (j : ℕ) : ‖u j * r^j * f (r^j)‖ ≤ C*M*((j:ℝ)*r^j) := by
    rw [norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hr.1.le _)]
    have p := mul_le_mul_of_nonneg_right (hu j) (pow_nonneg hr.1.le j)
    refine (mul_le_mul p (hf _ (pow_mem hr j)) (abs_nonneg _) ((mul_nonneg
      (abs_nonneg _) (pow_nonneg hr.1.le _)).trans p)).trans_eq ?_
    ring
  have e := Summable.of_norm_bounded a.summable b
  refine ⟨e,?_⟩
  have m := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b a.summable
  have c := norm_tsum_le_tsum_norm m
  rw [norm_eq_abs] at c
  rw [test,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (c.trans (m.tsum_le_tsum b a.summable))
    (sq_nonneg _)).trans_eq ?_
  rw [a.tsum_eq]
  have : 1-r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  field_simp

theorem summable_test (hu : ∀ j, |u j| ≤ C * j) (hr : r ∈ Set.Ioo 0 1)
    (hf : Continuous f) : Summable (fun j => u j * r^j * f (r^j)) := by
  let F : ContinuousMap unitInterval ℝ := ⟨fun x => f x,hf.comp continuous_subtype_val⟩
  exact (summable_test_aux hu hr (f := f) (M := ‖F‖) fun x hx =>
    (norm_eq_abs _).ge.trans (F.norm_coe_le_norm ⟨x,hx⟩)).1

theorem mono_test (ht : Tendsto (abel u) (𝓝[<] 1) (𝓝 0)) (k : ℕ) :
    Tendsto (test u (fun x => x^k)) (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r^(k+1)) (𝓝[<] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,ev.mono fun r hr => pow_lt_one₀ hr.1.le hr.2 (by omega)⟩
    simpa using below.pow (k+1)
  have a := (ht.comp h).abs
  rw [abs_zero] at a
  apply squeeze_zero_norm' _ a
  filter_upwards [ev] with r hr
  have e (j : ℕ) : u j * r^j * (r^j)^k = u j * (r^(k+1))^j := by
    rw [← pow_mul,← pow_mul,show (k+1)*j = j+j*k by ring,pow_add,mul_assoc]
  simp only [comp_apply,norm_eq_abs,test,e,abel,abs_mul,abs_of_nonneg (sq_nonneg (_:ℝ))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hr.2.le)
    (sub_le_sub_left (pow_le_of_le_one hr.1.le hr.2.le (Nat.succ_ne_zero k)) _) 2) (abs_nonneg _)

theorem poly_test (hu : ∀ j, |u j| ≤ C * j)
    (ht : Tendsto (abel u) (𝓝[<] 1) (𝓝 0)) (p : Polynomial ℝ) :
    Tendsto (test u (fun x => p.eval x)) (𝓝[<] 1) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have t := hp.add hq
    rw [zero_add] at t
    refine t.congr' (ev.mono fun r hr => ?_)
    simp only [test,Polynomial.eval_add,mul_add]
    rw [Summable.tsum_add (summable_test hu hr p.continuous)
      (summable_test hu hr q.continuous),mul_add]
  | monomial k a =>
    have t := (mono_test ht k).const_mul a
    rw [mul_zero] at t
    refine t.congr' (Eventually.of_forall fun r => ?_)
    simp only [test,Polynomial.eval_monomial]
    rw [mul_left_comm,← tsum_mul_left]
    congr 1
    exact tsum_congr fun j => by ring

theorem continuous_test (hC : 0 < C) (hu : ∀ j, |u j| ≤ C * j)
    (ht : Tendsto (abel u) (𝓝[<] 1) (𝓝 0)) (hf : Continuous f) :
    Tendsto (test u f) (𝓝[<] 1) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let F : ContinuousMap unitInterval ℝ := ⟨fun x => f x,hf.comp continuous_subtype_val⟩
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 F (ε/2/C) (by positivity)
  have a (x) (hx : x ∈ unitInterval) : |p.eval x - f x| ≤ ε/2/C :=
    (norm_eq_abs _).ge.trans (((p.toContinuousMapOn unitInterval - F).norm_coe_le_norm
      ⟨x,hx⟩).trans hp.le)
  filter_upwards [ev,Metric.tendsto_nhds.mp (poly_test hu ht p) (ε/2) (by positivity)]
    with r hr h
  have e := (summable_test_aux (f := fun x => p.eval x - f x) hu hr a).2
  have b : C * (ε/2/C) * r ≤ ε/2 := by
    rw [mul_div_cancel₀ _ hC.ne']
    exact mul_le_of_le_one_right (by positivity) hr.2.le
  have d : test u (fun x => p.eval x - f x) r = test u (fun x => p.eval x) r - test u f r := by
    simp only [test,mul_sub]
    rw [Summable.tsum_sub (summable_test hu hr p.continuous) (summable_test hu hr hf),mul_sub]
  rw [d] at e
  rw [Real.dist_eq,sub_zero] at h ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h).1,(abs_le.mp e).2],
    by linarith [(abs_lt.mp h).2,(abs_le.mp e).1]⟩

end Abel

end PD3
