module

public import PD3.CoarseCount

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {D J : Finset I} {M t z m K θ : ℝ} {f : I → ℝ}

open Gap Gap.Wind Pin Pulse TraceArc MarkedCurrent PD3.Dyadic VectorOrder
variable {s ρ : ℝ} {n r k Q q₀ : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {P : Finset (Point 3 n)} {x : I → Point 3 n} {c : Bool}

open Gap.Conduct MeshLift
variable {L : ℝ}

open Real
variable {η : ℝ}

theorem incidence_bound (s : ℝ) (r : ℕ) (a : 0 ≤ m) (b : m/V n ≤ 1)
    (t₀ : 0 < t) (t₁ : t ≤ 1) (v : 0 < θ) (g : 0 < η) (l : η ≤ 1)
    (w : 10*η ≤ t*θ) (u : 1 ≤ η*m) (k : 2 ≤ t^2*θ*m)
    (h : |Nm s n/V n-θ| ≤ η) :
    |incidence s n r m θ t| ≤
      2*exp (-(η^2*m)) + (1/η^2)*(∫ ω, drift s n r ω^2 ∂law 3 s) := by
  rw [incidence,abs_of_nonneg (Law.nonneg_E _ fun _ => (missFit_range ..).1)]
  obtain ⟨i,e⟩ := average_integral (chooseSet (Point 3 n) (m/V n))
    (missFit_int s n r m θ t)
  rw [← e]
  have j : Integrable (fun ω => drift s n r ω^2) (law 3 s) := by
    simpa only [sq_abs] using drift_int s n r 2
  have p := integrable_const (μ := law 3 s) (2*exp (-(η^2*m)))
  have q := j.const_mul (1/η^2)
  refine (integral_mono i (p.add q) (conditional_fit s r a b t₀ t₁ v g l w u k h)).trans_eq ?_
  rw [integral_add' p q,integral_const,probReal_univ,one_smul,integral_const_mul]

theorem incidence_decay :
    ∀ᶠ s : ℝ in atTop, 0 < theta 3 s → ∀ k R, admissible k R →
    ∀ q : ℕ, 2 ≤ q → ∀ t : ℝ, 0 < t → t ≤ 1 →
      PowerDecay (fun n => incidence s n (R n) (logRank q n) (theta 3 s) t) := by
  filter_upwards [drift_power,mass_limit] with s d z
  intro v k R a q b t g l
  let η := min 1 (t * theta 3 s/10)
  have p : 0 < η := lt_min one_pos (by positivity)
  have w : 10*η ≤ t*theta 3 s := by linarith only [min_le_right 1 (t*theta 3 s/10)]
  have j := ((exp_rank q b (pow_pos p 2)).prod (slow_const 2)).add
    ((d k R a).prod (slow_const (1/η^2)))
  refine j.mono ?_
  unfold MassLimit at z
  filter_upwards [rate_mem q,(rank_top q b).eventually (eventually_ge_atTop (1/η)),
    (rank_top q b).eventually (eventually_ge_atTop (2/(t^2*theta 3 s))),
    (Metric.tendsto_nhds.mp z η p)] with n f r e i
  rw [Real.dist_eq] at i
  exact incidence_bound s _ (Nat.cast_nonneg _) f.2 g l v p (min_le_left ..) w
    ((div_le_iff₀' p).mp r) ((div_le_iff₀' (by positivity)).mp e) i.le

/-- The actual law. No coefficient, path limit or winding bound is assumed. -/
theorem bias_lower :
    ∀ᶠ s : ℝ in atTop, 0 < theta 3 s → ∀ q : ℕ, 2 ≤ q → ∀ c : Bool, ∀ K t : ℝ,
      0 < t → 10000000*t ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, -(10000000*t*(1+K^2))-ε ≤ bias s n c (logRank q n) (theta 3 s) t K := by
  filter_upwards [vector_shuffle,statistic_slow,incidence_decay,penalty_limit,
    eventually_gt_atTop 0] with s sh sc inc pen hs
  intro hθ q b c K t p l ε y
  have tl : t ≤ 1 := by linarith
  obtain ⟨R,k,r,d⟩ := sh
  obtain ⟨W,v,f⟩ := sc q (theta 3 s) t K p.le tl
  obtain ⟨L,j,g,w⟩ := cut_scale v
  obtain ⟨Q,a,u⟩ := ((pen k R r d q (theta 3 s) t K L j).and
    (logRank_large ((slow_const 4).mul (logRank_slow q)))).exists
  obtain ⟨z,i,e⟩ := reading_gap d q Q (theta 3 s) t K
  have o := overhead_limit b j (inc hθ k R r q b t p tl) w (a z i)
  filter_upwards [rate_mem q,f,g,u,e,o.eventually (ge_mem_nhds y)] with n t₀ f₀ g₀ u₀ e₀ o₀
  have h := finite_bern hs (Nat.cast_nonneg _) u₀ t₀.2 p l g₀.1 g₀.2 (f₀ c)
    (fun J => e₀ J c)
  exact sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl o₀))

end Coarse
end Marks

end PD3
