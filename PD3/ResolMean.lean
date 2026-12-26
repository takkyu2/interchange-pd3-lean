module

public import PD3.ResolSelect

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


open Current.Resol

variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d k : ℕ} {good : (I → Bool) → Prop}

open Layout
variable {w : I → Bool}

def shiftBand (G : Ground X) (T : ℕ) (f : I → ℝ) (Q : ℝ) (u : X → ℝ)
    (w : I → Bool) :=
  ∑ x, 2 * clamp Q (u x) * (D.wired w).signed f (Tent.weight G T x)

theorem center_band (good : (I → Bool) → Prop) (G : Ground X) (T : ℕ) (f : I → ℝ)
    (Q : ℝ) (u : X → ℝ) :
    (joint D.p).E (D.bandMode G f T) ≤
    (joint D.p).E (D.returnSum good G T f Q u) + (joint D.p).E (D.shiftBand G T f Q u) := by
  let μ := joint D.p
  have r (x : X) :
      μ.E (fun w => (D.wired w).signed f (Tent.weight G T x) ^ 2) ≤
      μ.E (fun w => (D.wired w).returnCost good f (Tent.weight G T x) Q (u x)) +
      μ.E (fun w => 2 * clamp Q (u x) * (D.wired w).signed f (Tent.weight G T x)) := by
    rw [Law.const_mul]
    unfold returnCost
    rw [Law.add]
    exact predictor_center (g := D.test f (Tent.weight G T x)) D.p D.P good
      (GateCharge.conserved _ _ _) (clamp Q (u x))
  have y := sum_le_sum (s := univ) (fun x _ => r x)
  rw [sum_add_distrib,← μ.sum univ (fun x w => (D.wired w).signed f (Tent.weight G T x)^2),
    ← μ.sum univ (fun x w => (D.wired w).returnCost good f (Tent.weight G T x) Q (u x)),
    ← μ.sum univ (fun x w => 2 * clamp Q (u x) *
      (D.wired w).signed f (Tent.weight G T x))] at y
  unfold bandMode Tent.band
  simp only [current_eq]
  exact y

namespace Window
variable {D} (C : Chart 3 N G) (v : D.Window G l h K low)
  (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)
  (y : D.Axial G N f) (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : d ≤ T) (p : d^2 ≤ N)
  (c : 2^k ≤ d)

include v a b top endp line y e j₀ i p c

theorem return_bound (u : X → ℝ) (w : I → Bool) (z : 0 < (joint D.p).mass w) :
    let good := D.openCloud C B J R r q l
    let Q := ceiling B j R r t K low
    D.returnSum good G T f Q u w ≤
    restored N B j R r t τ K low / 2^k *
      (vol X + D.totalModes G f τ w + D.largeMode f w/d) +
      6*D.shortSum good G T f h k u w +
      vol X * restoreFee (vol X) K Q * ind (¬intact h good w) := by
  intro good Q
  by_cases m : intact h good w
  · rw [ind_false (not_not.mpr m),mul_zero,add_zero]
    exact v.intact_sum C a b top endp line y e j₀ i p c u z m
  rw [ind_true m,mul_one]
  exact (v.broken_sum C a b top endp line y e j₀ i p c u z).trans
    (add_le_add (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sq_nonneg _))) le_rfl)


theorem restored_average (u : X → ℝ) :
    let good := D.openCloud C B J R r q l
    let μ := joint D.p
    let Q := ceiling B j R r t K low
    μ.E (D.bandMode G f T) ≤
      restored N B j R r t τ K low / 2^k *
        (vol X + μ.E (D.totalModes G f τ) + μ.E (D.largeMode f)/d) +
      6 * μ.E (D.shortSum good G T f h k u) +
      vol X * restoreFee (vol X) K Q * ((1+K*vol X/low) * μ.prob (fun w => ¬good w)) +
      μ.E (D.shiftBand G T f Q u) := by
  intro good μ Q
  refine (D.center_band good G T f Q u).trans (add_le_add ?_ le_rfl)
  have x := μ.mono_on (v.return_bound C a b top endp line y e j₀ i p c u)
  rw [Law.add,Law.add,Law.const_mul,Law.const_mul,Law.const_mul,
    Law.add,Law.add,Law.const] at x
  apply x.trans
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (v.setting_risk good)
    (by unfold restoreFee vol; positivity))
  simp only [div_eq_mul_inv,Law.mul_const,μ,good,le_refl]


end Window
end Probe
end Gap

end PD3
