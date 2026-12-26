module

public import PD3.VectorMoments

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace VectorOrder
open Gap Gap.Wind Marks Pulse Pin TraceArc MarkedCurrent PD3.Dyadic Real
set_option synthInstance.maxSize 512
variable {s H L ε : ℝ} {n r m : ℕ} {d : Fin 3} {ω : Ω} {σ : State n}
  {I : Type} [Fintype I] [DecidableEq I]

def Diagonal (s K : ℝ) (R : ℕ → ℕ) :=
  ∀ᶠ q : ℕ in atTop, Tendsto (fun n =>
    avg s n (R n) (diagLoss (Fin (logRank q n)) K)) atTop (𝓝 0)

theorem diag_iff (hs : 0 < s) (K : ℝ) (R : ℕ → ℕ) :
    Diagonal s K R ↔ SelfAverages s K R := by
  unfold Diagonal SelfAverages
  simp_rw [diag_eq hs]
  constructor
  · intro a
    filter_upwards [a] with q h
    simpa only [mul_div_cancel_left₀ _ (show (3:ℝ) ≠ 0 by norm_num),zero_div] using
      h.div_const 3
  intro b
  filter_upwards [b] with q e
  simpa only [mul_zero] using e.const_mul 3

theorem joint_controls :
    ∀ᶠ s : ℝ in atTop, ∃ R k, admissible k R ∧ VectorReorders s R ∧ SnapMix s R ∧
      BatchSmall (fun q n => avg s n (R n) (vecPeak (Fin (logRank q n)))) ∧
      BatchSmall (fun q n => avg s n (R n) (vecTotal (Fin (logRank q n)))) ∧
      BatchSmall (fun q n => avg s n (R n) (vecEnergy (Fin (logRank q n))) - 3*coeff s n) ∧
      (∀ K, Diagonal s K R ↔ BernConcentration s K) := by
  filter_upwards [vector_shuffle,snap_of_reorders,high_small,Marks.total_small,square_small,self_iff,
    bern_iff_moments,eventually_gt_atTop 0] with s a b c d e z t hs
  obtain ⟨R,k,p,h⟩ := a
  have y := b k R p h.first
  refine ⟨R,k,p,h,y,?_,?_,?_,fun K =>
    (diag_iff hs K R).trans ((z k R p h.first y K).trans (t K).symm)⟩
  · exact ((c R).mul (slow_const 3)).congr fun _ _ => (peak_eq hs ..).symm
  · exact ((d k R p y).mul (slow_const 3)).congr fun _ _ => (total_eq hs ..).symm
  exact ((e k R p y).mul (slow_const 3)).congr fun q n => by rw [energy_eq hs,mul_sub]

end VectorOrder

end PD3
