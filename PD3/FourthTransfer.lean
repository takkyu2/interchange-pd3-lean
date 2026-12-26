module

public import PD3.FourthBatch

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

theorem BatchSmall.prod {f g : ℕ → ℕ → ℝ} (a : BatchSmall f) (b : BatchSmall g) :
    BatchSmall (fun q n => f q n * g q n) := by
  intro u h
  filter_upwards [a _ h,b.limit] with q x y
  simpa only [mul_assoc,zero_mul] using x.mul y

theorem BatchSmall.withApprox {f g : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (a : BatchSmall (fun q n => f q n - v n)) (b : BatchSmall g) (c : Polylog v) :
    BatchSmall (fun q n => f q n * g q n) :=
  ((a.prod b).add (b.mul c)).congr fun _ _ => by ring

def windingMoment (s : ℝ) (d n : ℕ) := ∫ ω, Phi s n ω ^ d ∂law 3 s

theorem err_small :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → Reorders s R → SnapMix s R →
      BatchSmall (fun q n => 24 * mixMean s n (R n) (logRank q n) 2 -
        13 * zzMean s n (R n) (logRank q n)) := by
  filter_upwards [power_transfer,total_small,high_small,winding_slow,
    eventually_gt_atTop 0] with s y a b w hs
  intro k R z v m
  have c := (a k R z m).add (b R)
  have e := BatchSmall.withApprox (y k R z v 4) c (w 4)
  apply BatchSmall.of_sq
  refine ((c.add (e.mul (slow_const 16))).mul (slow_const 324)).mono ?_
  filter_upwards with q
  filter_upwards with n
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (err_mean hs n (R n) _).trans_eq (by ring)

theorem fourth_small :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → Reorders s R → SnapMix s R →
      BatchSmall (fun q n => 24 * windingMoment s 2 n -
        13 * zzMean s n (R n) (logRank q n)) := by
  filter_upwards [err_small,power_transfer] with s a b
  intro k R z v m
  refine ((a k R z v m).sub ((b k R z v 2).mul (slow_const 24))).congr fun q n => ?_
  unfold windingMoment
  ring

theorem square_gap :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → SnapMix s R →
      BatchSmall (fun q n => markSquare s n (R n) (logRank q n)^2 - coeff s n ^ 2) := by
  filter_upwards [square_small,winding_slow] with s a b
  intro k R z m
  have c := a k R z m
  have p : Polylog (coeff s) := by
    unfold coeff
    simpa only [pow_one] using (slow_const 2).mul (b 1)
  exact ((c.prod c).add (c.mul ((slow_const 2).mul p))).congr fun _ _ => by ring


def empiricalLoss (s : ℝ) (n r m : ℕ) (K : ℝ) :=
  ∫ ω, incoming s n r (I := Fin m) (fun S y => (Z S y - K)^2) ω ∂law 3 s

theorem empiricalLoss_nn (s : ℝ) (n r m : ℕ) (K : ℝ) : 0 ≤ empiricalLoss s n r m K :=
  integral_nonneg fun _ => Law.nonneg_E _ (fun _ => sq_nonneg _)

theorem empirical_identity (hs : 0 < s) (n r m : ℕ) (K : ℝ) :
    Integrable (incoming s n r (I := Fin m) (fun S y => (Z S y - K)^2)) (law 3 s) ∧
    empiricalLoss s n r m K =
      zzMean s n r m - 2*K*markSquare s n r m + K^2 := by
  have x := zz_int (Fin m) hs n r
  have y := (squareAt_int (Fin m) hs n r).const_mul (2*K)
  have t : incoming s n r (I := Fin m) (fun S y => (Z S y - K)^2) =
      fun ω => zzAt (Fin m) s n r ω - 2*K*squareAt (Fin m) s n r ω + K^2 := by
    ext ω
    simp only [zzAt,squareAt,incoming,show ∀ v : ℝ, (v-K)^2 = v^2-2*K*v+K^2 from
      fun v => by ring, Law.add,Law.sub,Law.const_mul,Law.const]
  unfold empiricalLoss
  rw [t]
  refine ⟨(x.sub y).add (integrable_const _),?_⟩
  have v : Integrable (fun ω => zzAt (Fin m) s n r ω - 2*K*squareAt (Fin m) s n r ω)
      (law 3 s) := x.sub y
  rw [integral_add v (integrable_const _),integral_sub x y,integral_const_mul]
  simp [zzMean,markSquare]


open ProbabilityTheory

def spread (s : ℝ) (n : ℕ) :=
  24 * variance (Phi s n) (law 3 s) - 7 * coeff s n ^ 2

theorem spread_eq (hs : 0 < s) (n : ℕ) :
    spread s n = 24 * windingMoment s 2 n - 13 * coeff s n ^ 2 := by
  have x := variance_eq_sub
    ((memLp_two_iff_integrable_sq (measurable_Phi s n).aestronglyMeasurable).mpr
      (Phi_moments hs n 2))
  rw [spread,x]
  unfold windingMoment coeff
  change 24 * ((∫ ω, Phi s n ω ^ 2 ∂law 3 s) - (∫ ω, Phi s n ω ∂law 3 s)^2) - _ = _
  ring

theorem spread_transfer :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → Reorders s R → SnapMix s R →
      BatchSmall (fun q n => spread s n -
        13 * empiricalLoss s n (R n) (logRank q n) (coeff s n)) := by
  filter_upwards [fourth_small,square_small,winding_slow,eventually_gt_atTop 0] with s a b c hs
  intro k R z v m
  have p : Polylog (coeff s) := by
    unfold coeff
    simpa only [pow_one] using (slow_const 2).mul (c 1)
  refine ((a k R z v m).add ((b k R z m).mul ((slow_const 26).mul p))).congr fun q n => ?_
  rw [spread_eq hs,(empirical_identity hs _ _ _ _).2]
  ring

end Marks

end PD3
