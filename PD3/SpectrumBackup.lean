module

public import PD3.SpectrumScreen

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Spectrum
open Current Current.Moment
variable {X : Type} [Fintype X] {G : Ground X}
  {N B J j R r d t τ T e : ℕ} {K low M : ℝ}
variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq X]
  {D : Probe I X} {l : List I} {h : I → Bool} {f : I → ℝ}
  {q : ℝ} {s : X → X}
open Probe Probe.Layout
variable (C : Chart 3 N G) (v : D.Window G l h K low) (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (m : Fits M N d)

include v b m
theorem actual_bound (τ : ℕ) (A : Finset (I × X)) :
    conditional D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) D.w D.p A ≤
    sumCost G M d τ (fun _ => (K*vol X)^2) := by
  refine conditional_actual _ _ _ _ _ _ A v.active (coeff_pos m.positive.le d τ) ?_
  intro w u
  unfold arcs arcSize quad sumCost
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (coeff_pos m.positive.le d τ i)
  exact (arcs_le_mass (D.C₀.perm w) D.P (tests D G f τ i)).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
      ((v.wired u).mass_cap b.1 _ (wave_unit G τ i)) _)

include C
theorem backup_bound (τ e : ℕ) (A : Finset (I × X)) {W : ℝ} (w : 0 ≤ W) :
    M * conditional D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) D.w D.p A ≤
      invoice M K d τ e (vol X) (size D G f M d τ) W (risk (vol X) K) := by
  have c : 0 ≤ vol X := by unfold vol; positivity
  have y := D.totalModes_nonneg G f τ D.w
  have z := D.largeMode_nonneg f D.w
  refine (mul_le_mul_of_nonneg_left (actual_bound v b m τ A) m.positive.le).trans ?_
  refine (closed C v b.1 m.positive.le d τ e).weighted m c y z w
    (risk_pos c K) _ G ?_ ?_
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    unfold risk
    linarith only [sq_nonneg (K*vol X),mul_nonneg c (sq_nonneg (K*vol X))]
  intro i _ _
  rw [sum_const,nsmul_eq_mul,card_univ]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  change vol X * _ ≤ _
  unfold risk
  linarith only [sq_nonneg (K*vol X),mul_nonneg c (sq_nonneg (K*vol X))]

include a top endp

theorem opened_bound (A : Finset (I × X)) (u : A ⊆ D.P) (k : A.card ≤ e)
    (space : 4 * lengthNeeded e d < N) (r₀ : r ≤ d)
    (line : Gap.diagonal C (lengthNeeded e d) ⊆ insert D.x D.A) :
    M * conditional D.C₀.wiring D.P (coeff M d τ) (tests D G f τ) D.w D.p A ≤
      invoice M K d τ e (vol X) (size D G f M d τ) (openPrice B j R r t τ e K low)
        (risk (vol X) K * ind (unstable D C B J R r e q l)) := by
  by_cases p : unstable D C B J R r e q l
  · rw [ind_true p,mul_one]
    exact backup_bound C v b m τ e A (open_pos ..)
  have y := (Survey.mk D A).usable_of_line C space r₀ ((card_le_card inter_subset_right).trans k) line
  exact usable_bound C v a b top endp m A u k y p
    (mul_nonneg (risk_pos (by unfold vol; positivity) _) (ind_mem _).1)

end Spectrum
end Gap

end PD3
