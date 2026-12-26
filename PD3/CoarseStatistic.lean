module

public import PD3.CoarseMoments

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

theorem score_estimate (K x y : ℝ) (p : 0 ≤ t) (l : t ≤ 1) :
    score K t x y ^ 2 ≤ 16*(x^4+y^4)+2*(3*K^2+1)^2 := by
  have h : |score K t x y| ≤ 2*(x^2+y^2)+(3*K^2+1) := by
    rw [score,abs_le]
    constructor <;> linarith only [sq_nonneg (x-K+(y-K)),sq_nonneg (x-K-(y-K)),
      sq_nonneg (x+K),sq_nonneg (y+K),sq_nonneg (y-K),sq_nonneg x,sq_nonneg y,
      sq_nonneg K,mul_nonneg p (show 0 ≤ x^2+1 by positivity),
      mul_le_mul_of_nonneg_right l (show 0 ≤ x^2+1 by positivity)]
  have v := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at v
  refine v.trans ((sq_split ..).trans ?_)
  linarith only [sq_nonneg (x^2-y^2)]

theorem statistic_meas (s : ℝ) (n : ℕ) (c : Bool) (m θ t K : ℝ) (P : Finset (Point 3 n)) :
    Measurable (statistic s n c m θ t K P) := by
  have v := observed_meas s n c P
  have u := unpaid_meas s n c P
  unfold statistic score
  fun_prop

theorem input_four (hs : 0 < s) (P : Finset (Point 3 n)) (c : Bool) :
    Integrable (fun ω => unpaid s n c P ω ^ 4) (law 3 s) ∧
    Integrable (fun ω => observed s n c P ω ^ 4) (law 3 s) ∧
    ((∫ ω, unpaid s n c P ω ^ 4 ∂law 3 s) ≤ 128*(
      ((∫ ω, actualNet s 0 P ω ^ 4 ∂law 3 s)/V n^4)+
      ((∫ ω, actualNet s 1 P ω ^ 4 ∂law 3 s)/V n^4))) ∧
    ((∫ ω, observed s n c P ω ^ 4 ∂law 3 s) ≤ 128*(
      costPower s n 4 (P.image (Axis.site 0 n)) + costPower s n 4 (P.image (Axis.site 1 n)))) := by
  have a := doubled_four (unpaid_meas s n c P) (fun _ => sq_nonneg _)
    (unpaid_upper s n c P) (axisNet_four hs P 0).1 (axisNet_four hs P 1).1
  have b := doubled_four (observed_meas s n c P) (observed_nn s n c P)
    (observed_upper s n c P) (axial_four hs P 0).1 (axial_four hs P 1).1
  rw [(axisNet_four hs P 0).2,(axisNet_four hs P 1).2] at a
  rw [(axial_four hs P 0).2,(axial_four hs P 1).2] at b
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem statistic_sq (hs : 0 < s) (P : Finset (Point 3 n)) (c : Bool)
    (m θ K : ℝ) (p : 0 ≤ t) (l : t ≤ 1) :
    Integrable (fun ω => statistic s n c m θ t K P ω ^ 2) (law 3 s) ∧
    (∫ ω, statistic s n c m θ t K P ω ^ 2 ∂law 3 s) ≤
    16*((θ*m)^4*(∫ ω, unpaid s n c P ω ^ 4 ∂law 3 s) +
      (∫ ω, observed s n c P ω ^ 4 ∂law 3 s))+2*(3*K^2+1)^2 := by
  obtain ⟨u,v,_⟩ := input_four hs P c
  have d := u.const_mul ((θ*m)^4)
  have h := (d.add v).const_mul 16
  have g := h.add (integrable_const (2*(3*K^2+1)^2))
  have e (ω) := score_estimate K (θ*m*unpaid s n c P ω) (observed s n c P ω) p l
  simp only [mul_pow (θ*m)] at e
  have y : Integrable (fun ω => statistic s n c m θ t K P ω ^ 2) (law 3 s) := by
    refine g.mono' ((statistic_meas ..).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact e ω
  refine ⟨y,(integral_mono y g e).trans_eq ?_⟩
  rw [integral_add' h (integrable_const _),integral_const_mul,integral_add' d v,
    integral_const_mul,integral_const,probReal_univ,one_smul]

theorem statistic_slow :
    ∀ᶠ s : ℝ in atTop, ∀ q : ℕ, ∀ θ t K : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ W : ℕ → ℝ, Polylog W ∧ ∀ᶠ n in atTop, ∀ (c : Bool) (P : Finset (Point 3 n)),
        (∫ ω, statistic s n c (logRank q n) θ t K P ω ^ 2 ∂law 3 s) ≤ W n := by
  filter_upwards [net_moments,costPower_uniform,eventually_gt_atTop 0] with s g h hs
  intro q θ t K p l
  obtain ⟨u,a⟩ := g 3
  obtain ⟨v,b⟩ := h 3
  have x := slow_log.pow u
  have y := (slow_const (eraseRate 3)).mul (slow_log.pow v)
  have w := ((slow_const θ).mul (logRank_slow q)).pow 4
  refine ⟨_,((slow_const 16).mul ((w.mul ((slow_const 128).mul (x.add x))).add
    ((slow_const 128).mul (y.add y)))).add (slow_const (2*(3*K^2+1)^2)),?_⟩
  filter_upwards [a,b] with n d e c P
  obtain ⟨_,_,i,j⟩ := input_four hs P c
  refine (statistic_sq hs P c (logRank q n) θ K p l).2.trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_) (by norm_num)) le_rfl)
  · exact i.trans (mul_le_mul_of_nonneg_left (add_le_add (d _ _) (d _ _)) (by norm_num))
  exact j.trans (mul_le_mul_of_nonneg_left
    (add_le_add (e.2 _).2 (e.2 _).2) (by norm_num))

end Coarse
end Marks

end PD3
