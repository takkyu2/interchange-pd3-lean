module

public import PD3.PinGauge
public import PD3.PinSkewMoment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Current MeshLift
namespace Pin
open Marks Gap Gap.Wind VectorOrder ProbabilityTheory
set_option synthInstance.maxSize 512
variable {s K p H : ℝ} {n m r j : ℕ} {d e : Fin 3} {P : Finset (Point 3 n)} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {x : I → Point 3 n} {R : ℕ → ℕ}
open Splice Two Blocks Detect Pulse TraceArc MarkedCurrent PD3.Dyadic

theorem skew_transfer :
    ∀ᶠ s : ℝ in atTop, ∀ j R, admissible j R → ∀ K : ℝ,
      BatchSmall (fun q n => skewBern s (pinRate q n) n 0 1 (2*K) -
        avg s n (R n) (Blocks.gauge (I := Fin (logRank q n)) K diagonalVec diagonalVec)) := by
  filter_upwards [skew_batch,debitPin_small,failure_decay,eventually_gt_atTop 0]
    with s b y t hs
  intro j R p K
  have a : BatchSmall (fun q n => skewBatch s n (logRank q n) 0 1 (2*K) -
      avg s n (R n) (Blocks.gauge (I := Fin (logRank q n)) K diagonalVec diagonalVec)) := by
    refine BatchSmall.embed fun q => LogNegligible.power ?_
    refine ((t j R p _ (logRank_slow q)).add
      ((y j R p _ (logRank_slow q)).prod ((slow_const 4).mul (logRank_slow q)))).mono ?_
    exact Eventually.of_forall fun n => skew_batch_price hs K n _ _
  exact ((b 0 1 (2*K)).add a).congr fun _ _ => sub_add_sub_cancel ..

def BernSkew (s H : ℝ) :=
  ∀ᶠ q : ℕ in atTop, Tendsto (fun n => skewLoss s (pinRate q n) n 0 1 H) atTop (𝓝 0)

def skewClipped (s H : ℝ) :=
  ∀ᶠ q : ℕ in atTop, Tendsto (fun n => skewBern s (pinRate q n) n 0 1 H) atTop (𝓝 0)

theorem skew_clipped (hs : 0 < s) (b : BernConcentration s K) :
    skewClipped s (2*K) ↔ BernSkew s (2*K) := by
  constructor
  · intro y
    filter_upwards [y,b] with q h j
    have f (n : ℕ) := skew_sandwich hs (pinRate q n) n 0 1 K
    refine squeeze_zero (fun n => (sq_nonneg _).trans (f n).2.1)
      (fun n => (f n).2.2) ?_
    simpa only [mul_zero,zero_add] using (h.const_mul (1+12*K^2)).add (j.const_mul 24)
  intro y
  filter_upwards [y] with q h
  have f (n : ℕ) := skew_sandwich hs (pinRate q n) n 0 1 K
  refine squeeze_zero (fun n => (f n).1)
    (fun n => Real.le_sqrt_of_sq_le (f n).2.1) ?_
  simpa only [Real.sqrt_zero] using h.sqrt

theorem skew_iff :
    ∀ᶠ s : ℝ in atTop, ∀ j R, admissible j R → ∀ K : ℝ, BernConcentration s K →
      (Calibrated s K R diagonalVec diagonalVec ↔ BernSkew s (2*K)) := by
  filter_upwards [skew_transfer,eventually_gt_atTop 0] with s h hs
  intro j R p K b
  rw [← skew_clipped hs b]
  constructor
  · intro y
    filter_upwards [y,(h j R p K).limit] with q a t
    simpa only [sub_add_cancel,zero_add] using t.add a
  intro y
  filter_upwards [y,(h j R p K).limit] with q a t
  simpa only [sub_sub_cancel,sub_zero] using a.sub t

end Pin

end PD3
