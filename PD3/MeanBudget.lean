module

public import PD3.ExceptionalCost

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

theorem average_whole :
    (joint D.p).E (D.power f) ≤
      wholePrice N B j R r t τ K low *
        (vol X + (joint D.p).E (D.totalModes G f τ) + (joint D.p).E (D.largeMode f)/d) +
      D.penalty K low (D.openCloud C B J R r q l) := by
  let good := D.openCloud C B J R r q l
  apply (restore_estimate D.C₀.wiring D.p D.P good (GateCharge.spatial D.C₀ f)
    (GateCharge.conserved _ _ _)).trans
  refine add_le_add ?_ (((joint D.p).mono_on (v.dropped_whole C a b)).trans (v.penalty_le good))
  apply ((joint D.p).mono (v.kept_whole C a b top endp line)).trans_eq
  rw [Law.const_mul,Law.add,Law.add,Law.const]
  simp only [div_eq_mul_inv,Law.mul_const]

theorem average_band (e : 16*T ≤ N) (k : T ≤ 2^t) (g : d ≤ T) :
    (joint D.p).E (D.bandMode G f T) ≤
    bandPrice B j R r t τ K low *
      (vol X + (joint D.p).E (D.totalModes G f τ)/d + (joint D.p).E (D.largeMode f)/N) +
    vol X * (localFee r K + D.penalty K low (D.openCloud C B J R r q l)) := by
  let μ := joint D.p
  let good := D.openCloud C B J R r q l
  let u := fun x => D.test f (Tent.weight G T x)
  have z (x : X) (_ : x ∈ univ) := restore_estimate D.C₀.wiring D.p D.P good (u x)
    (GateCharge.conserved _ _ _)
  have h₀ := sum_le_sum z
  rw [sum_add_distrib,← μ.sum univ (fun x => measured D.C₀.wiring D.P (u x)),
    ← μ.sum univ (fun x => kept D.C₀.wiring D.p D.P good (u x)),
    ← μ.sum univ (fun x => dropped D.C₀.wiring D.p D.P good (u x))] at h₀
  have dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 16)
    (a.2.2.2.1.trans (a.2.2.2.2.1.trans line.1))
  apply (μ.mono (D.bandMode_le G f T)).trans
  apply h₀.trans
  refine add_le_add ?_ (v.drop_sum C a b (dp.trans_le g) (line.1.trans g))
  apply (μ.mono (fun w => v.kept_band C a b top endp line w e k g)).trans_eq
  rw [Law.const_mul,Law.add,Law.add,Law.const]
  simp only [div_eq_mul_inv,Law.mul_const,μ]

end Window
end Probe
end Gap

end PD3
