module

public import PD3.AbelBand

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Real
namespace Abel

variable {u v : ℕ → ℝ} {C K d ε : ℝ}

theorem upper (hC : 0 < C) (hu : ∀ j, |u j| ≤ C * j)
    (ht : Tendsto (abel u) (𝓝[<] 1) (𝓝 0)) (hd : 0 < d) (hε : 0 < ε)
    (h : ∀ n j : ℕ, (j:ℝ) ≤ 4*d*n → |u (n+j)-u n| ≤ ε/2*n) :
    ∀ᶠ n : ℕ in atTop, u n < ε*n := by
  have a := (continuous_test hC hu ht (bump_cont d)).comp rate_limit
  have b := band_pos hd
  have c : 0 < cut (3*d) := exp_pos _
  have z : 0 < d*(ε/2)*cut (3*d)*band d/4 := by positivity
  filter_upwards [a.eventually (gt_mem_nhds z),eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/d))]
    with n h₁ hn h₂
  by_contra! e
  have p : 1 ≤ d*n := by rw [mul_comm]; exact (div_le_iff₀ hd).mp h₂
  exact h₁.not_ge (bump_lower hu hd (half_pos hε) hn p fun j hj => by
    linarith [(abs_le.mp (h n j hj)).1])

theorem abel_deviation (h : regular v) (h0 : v 0 = 0) (hp : ∀ j, 0 ≤ v j)
    (t : Tendsto (abel v) (𝓝[<] 1) (𝓝 K)) :
    Tendsto (abel (fun j => v j - K*j)) (𝓝[<] 1) (𝓝 0) := by
  have a := t.sub (below.const_mul K)
  rw [mul_one,sub_self] at a
  refine a.congr' (ev.mono fun r hr => ?_)
  have q := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖r‖ < 1 by rw [norm_eq_abs,abs_of_pos hr.1]; exact hr.2)).mul_left K
  have b (j : ℕ) : (v j - K*j)*r^j = v j*r^j - K*(j*r^j) := by ring
  simp only [abel,b,Summable.tsum_sub (series h h0 hp hr) q.summable,q.tsum_eq,mul_sub]
  have : 1-r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  field_simp

/-- A geometric average determines every individual variance rate for a
stationary-increment process. No a priori linear bound is needed. -/
theorem recover (h : regular v) (h0 : v 0 = 0) (hp : ∀ j, 0 ≤ v j)
    (t : Tendsto (abel v) (𝓝[<] 1) (𝓝 K)) :
    Tendsto (fun j => v j/j) atTop (𝓝 K) := by
  obtain ⟨C,hC,hv⟩ := linear h h0 hp t
  let u := fun j : ℕ => v j - K*j
  have b : 0 < C+|K| := by positivity
  have hu (j) : |u j| ≤ (C+|K|)*j := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hp j),abs_mul,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j),add_mul]
    exact add_le_add_left (hv j) _
  have ht : Tendsto (abel u) (𝓝[<] 1) (𝓝 0) := abel_deviation h h0 hp t
  have ht' : Tendsto (abel (-u)) (𝓝[<] 1) (𝓝 0) := by
    unfold abel
    simpa only [abel,Pi.neg_apply,neg_mul,tsum_neg,mul_neg,neg_zero] using ht.neg
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,a⟩ := local_modulus h hp hC hv K (half_pos hε)
  have z := upper b (u := -u) (by simpa using hu) ht' hd hε
    (fun n j hj => by rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]; exact a n j hj)
  filter_upwards [upper b hu ht hd hε a,z,eventually_gt_atTop 0] with n hn q p
  simp only [Pi.neg_apply,u] at hn q
  have n' : (0:ℝ) < n := by positivity
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ n',div_lt_iff₀ n']
  constructor <;> linarith

end Abel

end PD3
