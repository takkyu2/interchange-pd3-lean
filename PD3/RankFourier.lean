module

public import PD3.RankPrice

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Blocks
open Marks Gap Gap.Wind Pulse VectorOrder
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ζ : Fin k → R3}
  {s u η : ℝ} {n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}

open Stein

def Fourier (s : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ),
    BatchSmall (fun q n => avg s n (R n) (residual (I := Fin (logRank q n)) ζ x))

theorem coefficient_slow :
    ∀ᶠ s : ℝ in atTop, Polylog (coeff s) := by
  filter_upwards [Marks.winding_slow] with s a
  have y := a 1
  simp only [pow_one] at y
  exact (slow_const 2).mul y

theorem mixed_small (hs : 0 < s) (p : Polylog (coeff s))
    (f : ∀ g, Polylog g → BatchSmall (fun q n =>
      ∫ ω, few (Fin (logRank q n)) s n (R n) (g n) ω ∂law 3 s))
    (a : BatchSmall (fun q n => avg s n (R n) (vecPeak (Fin (logRank q n)))))
    (t : BatchSmall (fun q n => avg s n (R n) (vecTotal (Fin (logRank q n)))))
    (d : BatchSmall (fun q n => avg s n (R n) (vecEnergy (Fin (logRank q n))) - 3*coeff s n))
    (ζ : Fin k → R3) (x : (Fin k → ℝ) → ℝ) :
    BatchSmall (fun q n => mixedError s n (R n) (logRank q n) ζ x) := by
  have h := (slow_const (fee (Fin k) 1)).mul ((slow_const 1).add
    ((slow_const (radius ζ ^ 2)).mul (((slow_const 3).mul p).add (slow_const 1))))
  refine varying_price h ?_
  intro g v l
  have b := (a.add t).mul (((slow_const 2).mul (v.pow 2)).mul (slow_const (radius ζ^2)))
  refine ⟨_,b.add ((f g v).mul (slow_const 2)),?_⟩
  filter_upwards [d.limit] with q e
  filter_upwards [e.eventually (ge_mem_nhds zero_lt_one)] with n y
  refine (mixed_price hs n (R n) (logRank q n) ζ x (l n)).trans ?_
  rw [add_assoc]
  refine add_le_add ?_ le_rfl
  have b := zero_lt_one.trans_le (l n)
  have c := fee_nn (Fin k) zero_le_one
  rw [show ∀ F B W : ℝ, F*(1/B)*W = F*W/B from fun F B W => by ring]
  gcongr
  linarith only [y]

theorem rank_fourier :
    ∀ᶠ s : ℝ in atTop, ∃ R k, admissible k R ∧ VectorReorders s R ∧ SnapMix s R ∧
      Fourier s R ∧ ∀ K, Diagonal s K R ↔ BernConcentration s K := by
  filter_upwards [joint_controls,coefficient_slow,few_small,eventually_gt_atTop 0] with s h p g hs
  obtain ⟨R,j,u,v,m,a,t,d,w⟩ := h
  refine ⟨R,j,u,v,m,?_,w⟩
  intro k ζ x
  refine ((mixed_small hs p (g j R u) a t d ζ x).sub (gap_small v ζ x)).congr fun q n => ?_
  rw [mixed_eq,add_sub_cancel_right]

end Blocks

end PD3
