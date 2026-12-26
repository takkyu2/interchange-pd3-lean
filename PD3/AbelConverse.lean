module

public import PD3.Tauber

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Real
namespace Abel

variable {v : ℕ → ℝ} {K r ε M : ℝ}

theorem affine (t : Tendsto (fun n => v n/n) atTop (𝓝 K)) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ n : ℕ, |v n - K*n| ≤ M + ε*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp t ε hε)
  let M := ∑ j ∈ range (N+1), |v j - K*j|
  refine ⟨M,fun n => ?_⟩
  by_cases a : n ≤ N
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact single_le_sum (f := fun j => |v j - K*j|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le a))
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have b := hN n (by omega)
  rw [Real.dist_eq] at b
  apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => abs_nonneg _)
  have c := mul_le_mul_of_nonneg_right b.le hn.le
  rwa [← abs_of_pos hn,← abs_mul,abs_of_pos hn,sub_mul,div_mul_cancel₀ _ hn.ne'] at c

theorem affine_bound (hr : r ∈ Set.Ioo 0 1) (h : ∀ n : ℕ, |v n - K*n| ≤ M + ε*n) :
    |abel v r - K*r| ≤ M*(1-r) + ε*r := by
  have g := hasSum_geometric_of_lt_one hr.1.le hr.2
  have p := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖r‖ < 1 by rw [norm_eq_abs,abs_of_pos hr.1]; exact hr.2)
  have a := (g.mul_left M).add (p.mul_left ε)
  let f := fun j : ℕ => (v j-K*j)*r^j
  have b (j : ℕ) : ‖f j‖ ≤ M*r^j+ε*(j*r^j) := by
    unfold f
    rw [norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr.1.le _)]
    exact (mul_le_mul_of_nonneg_right (h j) (pow_nonneg hr.1.le _)).trans_eq (by ring)
  have m := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b a.summable
  have c := norm_tsum_le_tsum_norm m
  rw [norm_eq_abs] at c
  have z : 1-r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  have e : abel v r - K*r = (1-r)^2 * ∑' j, f j := by
    have q : (fun j => v j*r^j) = fun j => f j + K*(j*r^j) := by funext j; unfold f; ring
    rw [abel,q,Summable.tsum_add m.of_norm (p.mul_left K).summable,(p.mul_left K).tsum_eq]
    field_simp
    ring
  rw [e,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (c.trans (m.tsum_le_tsum b a.summable))
    (sq_nonneg _)).trans_eq ?_
  rw [a.tsum_eq]
  field_simp

theorem converse (t : Tendsto (fun n => v n/n) atTop (𝓝 K)) :
    Tendsto (abel v) (𝓝[<] 1) (𝓝 K) := by
  suffices b : Tendsto (fun r => abel v r - K*r) (𝓝[<] 1) (𝓝 0) by
    simpa only [sub_add_cancel,mul_one,zero_add] using b.add (below.const_mul K)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hM⟩ := affine t (half_pos hε)
  have a := ((tendsto_const_nhds (x := (1:ℝ))).sub below).const_mul M |>.add
    (below.const_mul (ε/2))
  rw [sub_self,mul_zero,mul_one,zero_add] at a
  filter_upwards [ev,a.eventually (gt_mem_nhds (half_lt_self hε))] with r hr e
  rw [Real.dist_eq,sub_zero]
  exact (affine_bound hr hM).trans_lt e

end Abel

end PD3
