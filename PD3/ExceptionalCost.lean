module

public import PD3.SwitchRisk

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

def power (f : I → ℝ) := measured D.C₀.wiring D.P (GateCharge.spatial D.C₀ f)

def penalty (K low : ℝ) (good : (I → Bool) → Prop) :=
  6 * (K * vol X)^2 * (1 + K * vol X / low) * (joint D.p).prob (fun w => ¬good w)

def localFee (r : ℕ) (K : ℝ) := 5 * (729*K*(2*(r:ℝ)+1))^2

omit [DecidableEq X] in
theorem penalty_nonneg (b : 0 ≤ K) (k : 0 < low) (good : (I → Bool) → Prop) :
    0 ≤ D.penalty K low good := by
  have := ((joint D.p).prob_mem (fun w => ¬good w)).1
  unfold penalty vol
  positivity

theorem largeMode_le (f : I → ℝ) (w : I → Bool) :
    D.largeMode f w ≤ D.power f w := by
  rw [largeMode,uniform_eq,power,measured]
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) ?_
  · exact sum_nonneg fun _ _ => sq_nonneg _
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem bandMode_le (G : Ground X) (f : I → ℝ) (T : ℕ) (w : I → Bool) :
    D.bandMode G f T w ≤
    ∑ x, measured D.C₀.wiring D.P (D.test f (Tent.weight G T x)) w := by
  unfold bandMode Tent.band
  apply sum_le_sum
  intro x _
  rw [current_eq,signed,measured]
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) ?_
  · exact sum_nonneg fun _ _ => sq_nonneg _
  exact sum_nonneg fun _ _ => sq_nonneg _

namespace Window
variable {D} (C : Chart 3 N G) (v : D.Window G l h K low)
  (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)

include v

theorem penalty_le (good : (I → Bool) → Prop) :
    (joint D.p).E (fun w =>
      (6 * (K * vol X)^2) * ind (¬intact h good w)) ≤ D.penalty K low good := by
  rw [Law.const_mul,penalty,mul_assoc (6*(K*vol X)^2)]
  exact mul_le_mul_of_nonneg_left (v.setting_risk good) (by positivity)

include a b

theorem drop_sum (p : 0 < T) (e : r ≤ T) :
    (joint D.p).E (fun w => ∑ x, dropped D.C₀.wiring D.p D.P
      (D.openCloud C B J R r q l) (D.test f (Tent.weight G T x)) w) ≤
    vol X * (localFee r K + D.penalty K low (D.openCloud C B J R r q l)) := by
  let good := D.openCloud C B J R r q l
  have k := (joint D.p).mono_on (fun w u => sum_le_sum (s := univ)
    (fun x _ => v.dropped_tent C a b w u p e x))
  change _ ≤ (joint D.p).E (fun w => ∑ _ : X, (localFee r K +
    6*(K*vol X)^2 * ind (¬intact h good w))) at k
  rw [show (fun w => ∑ _ : X, (localFee r K + 6*(K*vol X)^2 * ind (¬intact h good w))) =
    (fun w => vol X * (localFee r K + 6*(K*vol X)^2 * ind (¬intact h good w)))
    from by funext w; rw [sum_const,nsmul_eq_mul,card_univ,vol]] at k
  rw [Law.const_mul,Law.add,Law.const] at k
  exact k.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (v.penalty_le good))
    (by unfold vol; positivity))

end Window
end Probe
end Gap

end PD3
