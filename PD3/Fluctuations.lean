module

public import PD3.FourthTransfer

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s C A H B : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}
  {W : Finset I → ℕ → ℝ}

open ProbabilityTheory

theorem spread_lower :
    ∀ᶠ s : ℝ in atTop, LogNegligible (fun n => max 0 (-spread s n)) := by
  filter_upwards [snap_reorders,spread_transfer] with s h g
  obtain ⟨R,k,z,v,m⟩ := h
  intro u t
  obtain ⟨q,b⟩ := (g k R z v m u t).exists
  rw [tendsto_zero_iff_norm_tendsto_zero] at b ⊢
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) b
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (le_max_left 0 (-spread s n))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have a := empiricalLoss_nn s n (R n) (logRank q n) (coeff s n)
  refine max_le (abs_nonneg _) ?_
  linarith only [a,neg_le_abs (spread s n -
    13*empiricalLoss s n (R n) (logRank q n) (coeff s n))]

theorem fluctuation_lower :
    ∀ᶠ s : ℝ in atTop, ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      logSide n ^ r * (7 * (coeff s n)^2 - 24 * variance (Phi s n) (law 3 s)) < ε := by
  filter_upwards [spread_lower] with s a
  intro r ε p
  filter_upwards [(a _ (slow_log.pow r)).eventually (gt_mem_nhds p)] with n e
  rw [← neg_sub,← spread]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (le_max_right ..) (pow_nonneg (logSide_nn n) r)) e

def quadraticLoss (s K : ℝ) (n : ℕ) :=
  24/13 * windingMoment s 2 n - 2*K*coeff s n + K^2

theorem loss_transfer :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → Reorders s R → SnapMix s R →
      ∀ K : ℝ, BatchSmall (fun q n =>
        empiricalLoss s n (R n) (logRank q n) K - quadraticLoss s K n) := by
  filter_upwards [fourth_small,square_small,eventually_gt_atTop 0] with s a b hs
  intro k R z v m K
  refine (((a k R z v m).mul (slow_const (-1/13))).add
    ((b k R z m).mul (slow_const (-2*K)))).congr fun q n => ?_
  rw [quadraticLoss,(empirical_identity hs _ _ _ _).2]
  ring

theorem mean_square_le (hs : 0 < s) (n r m : ℕ) (K : ℝ) :
    (markSquare s n r m - K)^2 ≤ empiricalLoss s n r m K := by
  have v := empiricalLoss_nn s n r m (markSquare s n r m)
  rw [(empirical_identity hs _ _ _ _).2] at v ⊢
  linarith only [v]

def SelfAverages (s K : ℝ) (R : ℕ → ℕ) :=
  ∀ᶠ q : ℕ in atTop,
    Tendsto (fun n => empiricalLoss s n (R n) (logRank q n) K) atTop (𝓝 0)

variable {K : ℝ}

theorem SelfAverages.mean (a : SelfAverages s K R) (hs : 0 < s)
    (t : BatchSmall (fun q n => markSquare s n (R n) (logRank q n) - coeff s n)) :
    Tendsto (coeff s) atTop (𝓝 K) := by
  obtain ⟨q,e,c⟩ := (a.and t.limit).exists
  have b := e.sqrt
  rw [Real.sqrt_zero] at b
  have v : Tendsto (fun n => markSquare s n (R n) (logRank q n)) atTop (𝓝 K) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) b
    rw [Real.dist_eq]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact mean_square_le hs _ _ _ _)
  simpa only [sub_sub_cancel,sub_zero] using v.sub c

theorem SelfAverages.second (a : SelfAverages s K R)
    (t : BatchSmall (fun q n => empiricalLoss s n (R n) (logRank q n) K - quadraticLoss s K n))
    (c : Tendsto (coeff s) atTop (𝓝 K)) :
    Tendsto (windingMoment s 2) atTop (𝓝 (13*K^2/24)) := by
  obtain ⟨q,e,b⟩ := (a.and t.limit).exists
  have z : Tendsto (quadraticLoss s K) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel,sub_zero] using e.sub b
  have l := (((z.add (c.const_mul (2*K))).sub_const (K^2)).const_mul (13/24))
  rw [show (13:ℝ)/24 * (0+2*K*K-K^2) = 13*K^2/24 by ring] at l
  exact l.congr (fun n => by unfold quadraticLoss; ring)


theorem self_of_upper (c : Tendsto (coeff s) atTop (𝓝 K)) (v : MomentUpper s (13*K^2/24) 2)
    (t : BatchSmall (fun q n => empiricalLoss s n (R n) (logRank q n) K - quadraticLoss s K n)) :
    SelfAverages s K R := by
  filter_upwards [t.limit] with q u
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (empiricalLoss_nn ..),?_⟩
  intro b hb
  filter_upwards [u.eventually (gt_mem_nhds (show 0 < b/3 by positivity)),
    v (13*K^2/24+b/8) (by linarith),
    (c.const_mul (2*K)).eventually (lt_mem_nhds (show 2*K*K-b/3 < 2*K*K by linarith))]
    with n e h z
  unfold quadraticLoss windingMoment at e
  linarith only [e,h,z,hb]

theorem self_iff :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → Reorders s R → SnapMix s R →
      ∀ K : ℝ, SelfAverages s K R ↔
        Tendsto (coeff s) atTop (𝓝 K) ∧ MomentUpper s (13*K^2/24) 2 := by
  filter_upwards [square_small,loss_transfer,eventually_gt_atTop 0] with s x y hs
  intro k R z v m K
  have g := y k R z v m K
  constructor
  · intro h
    have a := h.mean hs (x k R z m)
    exact ⟨a,fun _ hb => (h.second g a).eventually (gt_mem_nhds hb)⟩
  exact fun h => self_of_upper h.1 h.2 g


theorem strong_iff_empirical :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ (K : ℝ) (R : ℕ → ℕ) (k : ℕ),
      Physical s K ∧ Joint s K ∧ admissible k R ∧ Reorders s R ∧
      SnapMix s R ∧ SelfAverages s K R := by
  constructor
  · rintro ⟨s₀,p,h⟩
    filter_upwards [eventually_ge_atTop s₀,snap_reorders,self_iff] with s u a b
    obtain ⟨K,c⟩ := h s u
    obtain ⟨R,k,z,v,m⟩ := a
    have hs := p.trans_le u
    have l := c.2.2.2.2.1
    refine ⟨K,R,k,c.2.1,c.2.2.2.1,z,v,m,(b k R z v m K).mpr ⟨?_,l.upper hs⟩⟩
    unfold coeff
    simpa only [show 2*(K/2) = K by ring] using l.2.2.2.1.const_mul 2
  intro h
  obtain ⟨s₀,l⟩ := eventually_atTop.1 ((h.and self_iff).and (eventually_gt_atTop 0))
  refine ⟨s₀,(l _ le_rfl).2,fun s hs => ?_⟩
  obtain ⟨⟨⟨K,R,k,p,j,z,v,m,t⟩,b⟩,u⟩ := l _ hs
  exact ⟨K,(conclusions_iff u).mpr ⟨p,j,((b k R z v m K).mp t).2⟩⟩

end Marks

end PD3
