module

public import PD3.MeanBudget

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Probe
open Current
open Current.Damped

variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}


variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d : ℕ} {good : (I → Bool) → Prop}

open Layout
variable {w u : I → Bool}

namespace Window
variable {D} (C : Chart 3 N G) (v : D.Window G l h K low)
  (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

include v a b top endp line

theorem all_scales :
    (joint D.p).E (D.totalModes G f τ) ≤
    ((τ:ℝ)+1) * ((27*K*d)^2 * vol X +
      bandPrice B j R r t τ K low *
        (vol X + (joint D.p).E (D.totalModes G f τ)/d + (joint D.p).E (D.largeMode f)/N) +
      vol X * (localFee r K + D.penalty K low (D.openCloud C B J R r q l))) := by
  let μ := joint D.p
  let S := (27*K*d)^2 * vol X
  let L := bandPrice B j R r t τ K low *
    (vol X + μ.E (D.totalModes G f τ)/d + μ.E (D.largeMode f)/N)
  let Q := vol X * (localFee r K + D.penalty K low (D.openCloud C B J R r q l))
  have u : 0 ≤ vol X := by unfold vol; positivity
  have z : 0 ≤ L := by
    have := (prices_nonneg N B j R r t τ K low).2
    have := μ.nonneg_E (D.largeMode_nonneg f)
    have := μ.nonneg_E (D.totalModes_nonneg G f τ)
    unfold L
    positivity
  have y : 0 ≤ Q := by
    have := D.penalty_nonneg v.bound v.positive (D.openCloud C B J R r q l)
    unfold Q localFee
    positivity
  have e (i : ℕ) (h : i ∈ range (τ+1)) : μ.E (D.bandMode G f (2^i)) ≤ S + L + Q := by
    obtain ⟨e,k⟩ := endp.radius top (Nat.le_of_lt_succ (mem_range.mp h))
    rcases le_total d (2^i) with j|j
    · have p : 0 ≤ S := mul_nonneg (sq_nonneg _) u
      exact (v.average_band C a b top endp line e k j).trans
        (add_le_add (le_add_of_nonneg_left p) le_rfl)
    refine (μ.mono_on (g := fun _ => S) (fun w p =>
      (v.wired p).small_band C b.1 (by positivity) j)).trans ?_
    rw [Law.const]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right z) y
  change μ.E (fun w => ∑ i ∈ range (τ+1), D.bandMode G f (2^i) w) ≤ _
  rw [μ.sum _ (fun i => D.bandMode G f (2^i))]
  refine (sum_le_sum e).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]

end Window
end Probe
end Gap

end PD3
