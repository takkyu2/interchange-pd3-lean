module

public import PD3.SpectrumPair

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

def sealedPrice (N B j R r t τ : ℕ) (K low : ℝ) :=
  wholePrice N B j R r t τ K low + bandPrice B j R r t τ K low + localFee r K

theorem sealed_pos (N B j R r t τ : ℕ) (K low : ℝ) :
    0 ≤ sealedPrice N B j R r t τ K low := by
  obtain ⟨x,y⟩ := prices_nonneg N B j R r t τ K low
  unfold sealedPrice localFee
  positivity

include C v a b top endp m

theorem sealed_bound (line : D.PinSpan G N r d) (e : ℕ) :
    M*(∑ i, coeff M d τ i * payment D.C₀.wiring D.P D.w D.p
      (D.openCloud C B J R r q l) (tests D G f τ i)) ≤
      invoice M K d τ e (vol X) (size D G f M d τ)
        (sealedPrice N B j R r t τ K low)
        (risk (vol X) K * ind (¬intact h (D.openCloud C B J R r q l) D.w)) := by
  let F (u : X → ℝ) := payment D.C₀.wiring D.P D.w D.p
    (D.openCloud C B J R r q l) (D.test f u)
  have c : 0 ≤ vol X := by unfold vol; positivity
  have u := closed C v b.1 m.positive.le d τ e
  obtain ⟨x,y⟩ := prices_nonneg N B j R r t τ K low
  have k : 0 ≤ localFee r K := by unfold localFee; positivity
  refine u.pair m c (D.totalModes_nonneg ..) (D.largeMode_nonneg ..) x y k
    (mul_nonneg (risk_pos c K) (ind_mem _).1) F G ?_ ?_
  · have eq : D.test f (fun _ => 1) = GateCharge.spatial D.C₀ f :=
      congrArg (GateCharge.spatial D.C₀)
        (show D.weightedField f (fun _ => 1) = f by funext i; simp [weightedField])
    unfold F payment
    rw [eq]
    exact add_le_add (v.kept_whole C a b top endp line D.w)
      ((v.dropped_whole C a b D.w v.active).trans
        ((risk_main c K _).trans (le_add_of_nonneg_left (mul_nonneg k c))))
  intro i hi hd
  obtain ⟨j₁,j₂⟩ := endp.radius top hi
  unfold F payment
  rw [sum_add_distrib]
  refine add_le_add (v.kept_band C a b top endp line D.w j₁ j₂ hd) ?_
  refine (sum_le_sum fun x _ => v.dropped_tent C a b D.w v.active
    (show 0 < (2:ℕ)^i by positivity) (line.1.trans hd) x).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact risk_band c K (localFee r K) _

end Spectrum
end Gap

end PD3
