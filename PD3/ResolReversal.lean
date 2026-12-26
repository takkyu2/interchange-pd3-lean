module

public import PD3.ResolBrief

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
section
variable {D}

omit [DecidableEq X] [Fintype X] in
theorem Window.one_missing (v : D.Window G l h K low) {i : I} (e : h i = true)
    (A : (I → Bool) → Prop) :
    (joint D.p).prob (fun w => A (update w i false)) ≤ (joint D.p).prob A / low := by
  rw [le_div_iff₀' v.positive,Law.prob,Law.prob,← Law.const_mul,
    ← joint_refresh D.p i (fun w => ind (A w))]
  apply Law.mono
  intro w
  have b : low ≤ (D.p i).mass false := by
    rw [v.rates]
    exact Flags.both v.positive v.half e false
  unfold refresh Law.E
  rw [Fintype.sum_bool]
  rw [add_comm]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right b (ind_mem _).1)
    (mul_nonneg ((D.p i).nonneg _) (ind_mem _).1)

omit [DecidableEq X] in
theorem Window.reversal_risk (v : D.Window G l h K low) (good : (I → Bool) → Prop) :
    (joint D.p).prob (fun w => ¬reversible h good w) ≤
      (1+2*K*vol X/low) * (joint D.p).prob (fun w => ¬good w) := by
  let A := fun w => ¬good w
  let E := fun w => ¬∀ i, h i = true → good (update w i false)
  let F := univ.filter (fun i => h i = true)
  let μ := joint D.p
  have b : μ.prob E ≤ ∑ i ∈ F, μ.prob (fun w => A (update w i false)) := by
    refine μ.prob_le_sum F (fun i w => A (update w i false)) (fun w e => ?_)
    unfold E at e
    push Not at e
    obtain ⟨i,d,k⟩ := e
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,d⟩,k⟩
  have m : μ.prob E ≤ K*vol X * (μ.prob A/low) := by
    refine (b.trans (sum_le_sum (fun i e => v.one_missing (mem_filter.mp e).2 A))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right v.candidates (div_nonneg (μ.prob_mem A).1 v.positive.le)
  let L := fun w => ¬intact h good w
  have c : μ.prob (fun w => ¬reversible h good w) ≤ μ.prob L + μ.prob E := by
    unfold Law.prob
    rw [← Law.add]
    apply μ.mono
    intro w
    refine (ind_mono ?_).trans (ind_or (L w) (E w))
    intro b
    by_contra! j
    have a := of_not_not j.1
    have t := j.2
    exact b ⟨a.1,fun i v => by rintro (_|_) <;> [exact t i v; exact a.2 i v]⟩
  refine c.trans ((add_le_add (v.setting_risk good) m).trans_eq ?_)
  change (1+K*vol X/low)*μ.prob A + K*vol X * (μ.prob A/low) =
    (1+2*K*vol X/low) * μ.prob A
  ring

end

variable {C : Chart 3 N G} {q : ℝ} {s : X → X} {f : I → ℝ}
  {T t τ d k : ℕ} {good : (I → Bool) → Prop}

open Layout
variable {w : I → Bool}

def briefError (G : Ground X) (l : List I) (K low : ℝ) (r k T : ℕ) (f : I → ℝ)
    (u : X → ℝ) (w : Environment I) :=
  ∑ x, (D.brief G l K low r (rate (2^k)) f (Tent.weight G T x) w - u x)^2

namespace Window
variable {D} (C : Chart 3 N G) (v : D.Window G l h K low)
  (a : proper N B J j R r q)
  (b : D.Sectioned G N f) (top : Moving.Top N t) (endp : Tent.RangeEnd N τ)
  (line : D.PinSpan G N r d)
  (y : D.Axial G N f) (e : 16*T ≤ N) (j₀ : T ≤ 2^t) (i : d ≤ T) (p : d^2 ≤ N)
  (c : 2^k ≤ d)

include v a b top endp line y e j₀ i p c
theorem brief_bound (u : X → ℝ) (w : I → Bool) (z : 0 < (joint D.p).mass w) :
    let good := D.openCloud C B J R r q l
    let Q := ceiling B j R r t K low
    D.returnSum good G T f Q u w ≤
    restored N B j R r t τ K low / 2^k *
      (vol X + D.totalModes G f τ w + D.largeMode f w/d) +
      6*D.briefError G l K low r k T f u (h,w) +
      vol X * restoreFee (vol X) K Q * ind (¬reversible h good w) := by
  intro good Q
  by_cases m : reversible h good w
  · rw [ind_false (not_not.mpr m),mul_zero,add_zero]
    obtain ⟨_,g⟩ := openCloud.layout a m.1
    have l₁ := (v.wired z).brief_exact g (f := f) b m
    have eq : D.briefError G l K low r k T f u (h,w) = D.shortSum good G T f h k u w := by
      exact sum_congr rfl fun x _ => congrArg (fun t => (t-u x)^2) (l₁ _ k)
    rw [eq]
    exact v.intact_sum C a b top endp line y e j₀ i p c u z m.intact
  rw [ind_true m,mul_one]
  exact (v.broken_sum C a b top endp line y e j₀ i p c u z).trans
    (add_le_add (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sq_nonneg _))) le_rfl)


theorem brief_average (u : X → ℝ) :
    let good := D.openCloud C B J R r q l
    let μ := joint D.p
    let Q := ceiling B j R r t K low
    μ.E (D.bandMode G f T) ≤
      restored N B j R r t τ K low / 2^k *
        (vol X + μ.E (D.totalModes G f τ) + μ.E (D.largeMode f)/d) +
      6 * μ.E (fun w => D.briefError G l K low r k T f u (h,w)) +
      vol X * restoreFee (vol X) K Q * ((1+2*K*vol X/low) * μ.prob (fun w => ¬good w)) +
      μ.E (D.shiftBand G T f Q u) := by
  intro good μ Q
  refine (D.center_band good G T f Q u).trans (add_le_add ?_ le_rfl)
  have x := μ.mono_on (v.brief_bound C a b top endp line y e j₀ i p c u)
  rw [Law.add,Law.add,Law.const_mul,Law.const_mul,Law.const_mul,
    Law.add,Law.add,Law.const] at x
  apply x.trans
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (v.reversal_risk good)
    (by unfold restoreFee vol; positivity))
  simp only [div_eq_mul_inv,Law.mul_const,μ,le_refl]


end Window
end Probe
end Gap

end PD3
