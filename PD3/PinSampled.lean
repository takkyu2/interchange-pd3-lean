module

public import PD3.PinClose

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
variable {x : I → Point 3 n}

theorem pin_sampled :
    ∀ᶠ s : ℝ in atTop,
      BatchSmall (fun q n => sampledPin s n (logRank q n) 1 - coeff s n) ∧
      BatchSmall (fun q n => 24 * windingMoment s 2 n - 13 * sampledPin s n (logRank q n) 2) := by
  filter_upwards [pin_close,snap_reorders,square_small,fourth_small] with s a h b c
  obtain ⟨R,k,z,t,v⟩ := h
  have e (d : ℕ) := BatchSmall.embed (fun q =>
    LogNegligible.power (a k R z _ (logRank_slow q) d))
  constructor
  · refine ((e 0).add (b k R z v)).congr fun q n => ?_
    simp only [sampledLive,livePower,markSquare,squareAt,incoming,zero_add,pow_one,
      sub_add_sub_cancel]
  refine ((c k R z t v).sub ((e 1).mul (slow_const 13))).congr fun q n => ?_
  change 24 * windingMoment s 2 n - 13 * zzMean s n (R n) (logRank q n) -
    13 * (sampledPin s n (logRank q n) 2 - zzMean s n (R n) (logRank q n)) = _
  ring

def pinLoss (s : ℝ) (n m : ℕ) (K : ℝ) :=
  ∫ ω, (batch (Fin m) (Point 3 n)).E (fun x => (pinnedZ s n ω x - K)^2) ∂law 3 s

theorem pinLoss_nn (s : ℝ) (n m : ℕ) (K : ℝ) : 0 ≤ pinLoss s n m K :=
  integral_nonneg fun _ => Law.nonneg_E _ (fun _ => sq_nonneg _)

theorem pinLoss_identity (hs : 0 < s) (n m : ℕ) (K : ℝ) :
    Integrable (fun ω => (batch (Fin m) (Point 3 n)).E
      (fun x => (pinnedZ s n ω x - K)^2)) (law 3 s) ∧
    pinLoss s n m K = sampledPin s n m 2 - 2*K*sampledPin s n m 1 + K^2 := by
  have x := pinPower_int (Fin m) hs n 2
  have y := (pinPower_int (Fin m) hs n 1).const_mul (2*K)
  have t (ω : Ω) : (batch (Fin m) (Point 3 n)).E
      (fun x => (pinnedZ s n ω x - K)^2) =
        pinPower (Fin m) s n 2 ω - 2*K*pinPower (Fin m) s n 1 ω + K^2 := by
    simp only [pinPower,show ∀ v : ℝ, (v-K)^2 = v^2-2*K*v+K^2 from
      fun v => by ring, Law.add,Law.sub,Law.const_mul,Law.const,pow_one]
  unfold pinLoss
  simp_rw [t]
  refine ⟨(x.sub y).add (integrable_const _),?_⟩
  have v : Integrable (fun ω => pinPower (Fin m) s n 2 ω - 2*K*pinPower (Fin m) s n 1 ω)
      (law 3 s) := x.sub y
  rw [integral_add v (integrable_const _),integral_sub x y,integral_const_mul]
  simp [sampledPin]


theorem pin_loss_transfer :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, BatchSmall (fun q n =>
      pinLoss s n (logRank q n) K - quadraticLoss s K n) := by
  filter_upwards [pin_sampled,eventually_gt_atTop 0] with s a hs
  intro K
  refine ((a.2.mul (slow_const (-1/13))).add
    (a.1.mul (slow_const (-2*K)))).congr fun q n => ?_
  rw [quadraticLoss,(pinLoss_identity hs _ _ _).2]
  ring

def Concentrates (s K : ℝ) :=
  ∀ᶠ q : ℕ in atTop, Tendsto (fun n => pinLoss s n (logRank q n) K) atTop (𝓝 0)

theorem concentration_iff :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, Concentrates s K ↔
      Tendsto (coeff s) atTop (𝓝 K) ∧ MomentUpper s (13*K^2/24) 2 := by
  filter_upwards [pin_loss_transfer,snap_reorders,self_iff,loss_transfer] with s a t b c
  obtain ⟨R,k,z,v,m⟩ := t
  intro K
  rw [← b k R z v m K]
  have e := ((a K).sub (c k R z v m K)).limit
  simp only [sub_sub_sub_cancel_right] at e
  constructor
  · intro h
    filter_upwards [h,e] with q p r
    simpa only [sub_sub_cancel,sub_zero] using p.sub r
  intro h
  filter_upwards [h,e] with q p r
  simpa only [sub_add_cancel,zero_add] using r.add p

theorem strong_iff_sampled :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ,
      Physical s K ∧ Joint s K ∧ Concentrates s K := by
  constructor
  · rintro ⟨s₀,p,h⟩
    filter_upwards [eventually_ge_atTop s₀,concentration_iff] with s u b
    obtain ⟨K,c⟩ := h s u
    have hs := p.trans_le u
    have l := c.2.2.2.2.1
    refine ⟨K,c.2.1,c.2.2.2.1,(b K).mpr ⟨?_,l.upper hs⟩⟩
    unfold coeff
    simpa only [show 2*(K/2) = K by ring] using l.2.2.2.1.const_mul 2
  intro h
  obtain ⟨s₀,l⟩ := eventually_atTop.1 ((h.and concentration_iff).and (eventually_gt_atTop 0))
  refine ⟨s₀,(l _ le_rfl).2,fun s hs => ?_⟩
  obtain ⟨⟨⟨K,p,j,t⟩,b⟩,u⟩ := l _ hs
  exact ⟨K,(conclusions_iff u).mpr ⟨p,j,((b K).mp t).2⟩⟩

end Marks

end PD3
