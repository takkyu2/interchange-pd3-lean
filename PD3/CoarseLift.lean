module

public import PD3.CoarseCost
public import PD3.BernCompare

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

def overhead (s : ℝ) (n r N : ℕ) (m θ t K L z W : ℝ) :=
  W/L + L*incidence s n r m θ t + penalty s n r N m θ t K L z +
   2*(4*L)*(N^2/V n) + 2*(4*L)*Real.exp (-(4*m)/2)

theorem finite_bern {N : ℕ} {W : ℝ} (hs : 0 < s) (u : 0 ≤ m) (w : 4*m ≤ N)
    (d : m/V n ≤ 1) (a : 0 < t) (l : 10000000*t ≤ 1) (j : 1 ≤ L) (k : W ≤ L)
    (g : ∀ P, (∫ ω, statistic s n c m θ t K P ω ^ 2 ∂law 3 s) ≤ W)
    (v : ∀ J : Finset (Fin N), |∫ ω, vectorGap s n r (reading J c m θ t K) ω ∂law 3 s| ≤ z) :
    -(10000000*t*(1+K^2)) ≤ bias s n c m θ t K + overhead s n r N m θ t K L z W := by
  have p := lt_of_lt_of_le zero_lt_one j
  have f : t ≤ 1 := by linarith
  have e := V_pos n
  have h : ∀ P, |price s n r c m θ t K L P| ≤ 4*L :=
    fun P => price_range hs P r j a.le f ((g P).trans k)
  have b := price_lift (by positivity) h u w (by positivity) d
    (by rw [vol_eq,mul_div_cancel₀ _ e.ne']) (fun J hJ =>
      lower_uniform J hs u p a l (fun P => (price_eval hs P r c m θ K L a.le f).1) (v J) hJ)
  rw [vol_eq] at b
  unfold overhead
  linarith only [b,price_bound hs r p a.le f g]

theorem large_rank (q : ℕ) (b : 2 ≤ q) (A : ℝ) :
    ∀ᶠ n in atTop, A*logSide n ≤ (logRank q n:ℝ) := by
  filter_upwards [logSide_top.eventually (eventually_ge_atTop 1),
    logSide_top.eventually (eventually_ge_atTop A)] with n u v
  exact (mul_le_mul_of_nonneg_right v (zero_le_one.trans u)).trans
    ((pow_two _).symm.le.trans ((pow_le_pow_right₀ u b).trans (Nat.le_ceil _)))

theorem rank_top (q : ℕ) (b : 2 ≤ q) :
    Tendsto (fun n => (logRank q n:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ logSide_top
  filter_upwards [large_rank q b 1] with n u
  rwa [one_mul] at u

theorem exp_rank (q : ℕ) (b : 2 ≤ q) {A : ℝ} (p : 0 < A) :
    PowerDecay (fun n => Real.exp (-(A*logRank q n))) := by
  apply Rapid.power
  apply rapid_exp
  intro k
  filter_upwards [large_rank q b (k/A)] with n u
  rwa [div_mul_eq_mul_div,div_le_iff₀' p] at u

theorem overflow_decay (q : ℕ) (b : 2 ≤ q) :
    PowerDecay (fun n => Real.exp (-(4*(logRank q n:ℝ))/2)) := by
  refine (exp_rank q b (show 0 < (2:ℝ) by norm_num)).mono ?_
  filter_upwards with n
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  linarith

theorem overhead_limit {q Q : ℕ} {L z W : ℕ → ℝ} (b : 2 ≤ q) (j : Polylog L)
    (i : PowerDecay (fun n => incidence s n (R n) (logRank q n) θ t))
    (y : Tendsto (fun n => W n/L n) atTop (𝓝 0))
    (h : Tendsto (fun n => penalty s n (R n) (logRank Q n) (logRank q n) θ t K (L n) (z n))
      atTop (𝓝 0)) :
    Tendsto (fun n => overhead s n (R n) (logRank Q n)
      (logRank q n) θ t K (L n) (z n) (W n)) atTop (𝓝 0) := by
  have a := (slow_const 2).mul ((slow_const 4).mul j)
  have v : PowerDecay (fun n => (logRank Q n:ℝ)^2/V n) := by
    simpa only [one_mul,div_eq_mul_inv] using volume_small.prod ((logRank_slow Q).pow 2)
  simpa only [overhead,zero_add] using
    (((y.add (i.prod j).limit).add h).add (v.prod a).limit).add ((overflow_decay q b).prod a).limit

theorem cut_scale {W : ℕ → ℝ} (p : Polylog W) :
    ∃ L : ℕ → ℝ, Polylog L ∧ (∀ᶠ n in atTop, 1 ≤ L n ∧ W n ≤ L n) ∧
      Tendsto (fun n => W n / L n) atTop (𝓝 0) := by
  refine ⟨fun n => logSide n*(1+|W n|),
    slow_log.mul ((slow_const 1).add p.abs),?_,?_⟩
  · filter_upwards [logSide_top.eventually (eventually_ge_atTop 1)] with n y
    have w := le_mul_of_one_le_left (show 0 ≤ 1+|W n| by positivity) y
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans w,
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)).trans w⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (logSide_top.const_div_atTop 1)
  filter_upwards [logSide_top.eventually (eventually_gt_atTop 0)] with n y
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < logSide n*(1+|W n|)),
    div_le_div_iff₀ (by positivity) y]
  linarith

end Coarse
end Marks

end PD3
