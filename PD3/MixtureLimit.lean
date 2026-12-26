module

public import PD3.Mixture

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
open Separation
variable {A : ℝ}
open Real
variable {β : ℝ} {α : Fin k → ℝ}

open Stein
variable {a B K : ℝ}


def threshold (s : ℝ) (n : ℕ) := cutAt n (3 * coeff s n + 1) ^ 2

theorem threshold_pos (s : ℝ) (n : ℕ) : 0 < threshold s n :=
  pow_pos (cutAt_pos ..) _

theorem sensitivity_slow (h : Polylog (coeff s)) (a : ℝ) (α : Fin k → ℝ) (ζ : Fin k → R3) :
    Polylog (fun n => sensitivity α a (radius ζ^2 * threshold s n)) := by
  have t : Polylog (threshold s) := (cutAt_slow (((slow_const 3).mul h).add (slow_const 1))).pow 2
  exact (slow_const _).add ((slow_const _).mul ((slow_const _).mul
    ((slow_const _).mul ((slow_const _).mul t))))

theorem threshold_estimate (e : avg s n r (vecEnergy I) - 3 * coeff s n ≤ 1)
    (b : 0 < logSide n) :
    (2/threshold s n) * avg s n r (vecEnergy I) ≤ 2/logSide n := by
  have a : avg s n r (vecEnergy I) ≤ |3*coeff s n + 1| :=
    (by linarith only [e] : avg s n r (vecEnergy I) ≤ 3*coeff s n + 1).trans (le_abs_self _)
  rw [div_mul_eq_mul_div,mul_div_assoc,show 2 / logSide n = 2 * (1 / logSide n) by ring]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right a (threshold_pos s n).le).trans (cutAt_price b)) (by norm_num)

theorem mixture_limit (hs : 0 < s) (p : admissible m R) (v : Ranked s)
    (b : 0 < theta 3 s) (d : MassLimit s) (g : Polylog (coeff s))
    (bu : BatchSmall (fun q => budgetAvg s R (logRank q)))
    (h : BatchSmall (fun q n => avg s n (R n) (vecEnergy (Fin (logRank q n))) - 3*coeff s n))
    (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ) :
    ∀ᶠ q : ℕ in atTop, Tendsto (fun n =>
      (∫ ω, empirical (Fin (logRank q n)) s n (R n) ζ α β ω ∂law 3 s) -
        avg s n (R n) (predicted (I := Fin (logRank q n)) ζ α β)) atTop (𝓝 0) := by
  obtain ⟨a,t,z⟩ := exists_between b
  unfold MassLimit at d
  filter_upwards [bu.limit,bu _ (sensitivity_slow g a α ζ),h.limit] with q c f w
  refine resolve_zero v b p c f (logSide_top.const_div_atTop 2) k (fun η hη => ?_)
  filter_upwards [logRank_pos q,logSide_top.eventually (eventually_gt_atTop 0),
    d.eventually (le_mem_nhds z),w.eventually (ge_mem_nhds zero_lt_one)] with n nn l u r e
  let _ : Nonempty (Fin (logRank q n)) := ⟨⟨0,nn⟩⟩
  exact (mixture_price (I := Fin (logRank q n)) hs hη e t u (threshold_pos s n) ζ α β).trans
    (add_le_add le_rfl (threshold_estimate r l))


/-- A Gaussian transform formula at the true physical ranks. Only the
empirical covariance of incoming arcs still depends on the extra marks. -/
def MixtureLaw (s : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ), ∀ᶠ q : ℕ in atTop,
    Tendsto (fun n => (∫ ω, observed s n ζ α β ω ∂law 3 s) -
      ∫ ω, empirical (Fin (logRank q n)) s n (R n) ζ α β ω ∂law 3 s) atTop (𝓝 0)

theorem mixture_law :
    ∀ᶠ s : ℝ in atTop, ∃ R m, admissible m R ∧ VectorReorders s R ∧ SnapMix s R ∧
      EmpiricalLaw s R ∧ PredictedLaw s R ∧ MixtureLaw s R ∧
      BatchSmall (fun q => budgetAvg s R (logRank q)) ∧
      (∀ K, Diagonal s K R ↔ BernConcentration s K) := by
  obtain ⟨s₀,_,init⟩ := ranked_and_mass
  filter_upwards [predicted_law,square_small,coefficient_slow,eventually_ge_atTop s₀,
    eventually_gt_atTop 0] with s y x g t hs
  obtain ⟨_,b,v,_,d,_⟩ := init s t
  obtain ⟨R,m,p,h,a,c,l,z,u⟩ := y
  refine ⟨R,m,p,h,a,c,l,?_,z,u⟩
  have e : BatchSmall (fun q n =>
      avg s n (R n) (vecEnergy (Fin (logRank q n))) - 3*coeff s n) := by
    refine ((x m R p a).mul (slow_const 3)).congr fun q n => ?_
    rw [energy_eq hs,mul_sub]
  intro k ζ α β
  filter_upwards [l k ζ α β,mixture_limit hs p v b d g z e ζ α β] with q r f
  simpa only [sub_zero,sub_sub_sub_cancel_right] using r.sub f


end Blocks

end PD3
