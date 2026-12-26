module

public import PD3.DroppedBudget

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

variable {D}

omit [DecidableEq X] [Fintype X] in
theorem Window.one_setting (v : D.Window G l h K low) {i : I} (e : h i = true)
    (A : (I → Bool) → Prop) :
    (joint D.p).prob (fun w => A (update w i true)) ≤ (joint D.p).prob A / low := by
  rw [le_div_iff₀' v.positive,Law.prob,Law.prob,← Law.const_mul,
    ← joint_refresh D.p i (fun w => ind (A w))]
  apply Law.mono
  intro w
  have b : low ≤ (D.p i).mass true := by
    rw [v.rates]
    exact Flags.both v.positive v.half e true
  unfold refresh Law.E
  rw [Fintype.sum_bool]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right b (ind_mem _).1)
    (mul_nonneg ((D.p i).nonneg _) (ind_mem _).1)

theorem Window.setting_risk (v : D.Window G l h K low) (good : (I → Bool) → Prop) :
    (joint D.p).prob (fun w => ¬intact h good w) ≤
      (1+K*vol X/low) * (joint D.p).prob (fun w => ¬good w) := by
  let A := fun w => ¬good w
  let E := fun w => ¬∀ i, h i = true → good (update w i true)
  let F := univ.filter (fun i => h i = true)
  let μ := joint D.p
  have b : μ.prob E ≤ ∑ i ∈ F, μ.prob (fun w => A (update w i true)) := by
    refine μ.prob_le_sum F (fun i w => A (update w i true)) (fun w e => ?_)
    unfold E at e
    push Not at e
    obtain ⟨i,d,k⟩ := e
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,d⟩,k⟩
  have m : μ.prob E ≤ K*vol X * (μ.prob A/low) := by
    refine (b.trans (sum_le_sum (fun i e => v.one_setting (mem_filter.mp e).2 A))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right v.candidates (div_nonneg (μ.prob_mem A).1 v.positive.le)
  have c : μ.prob (fun w => ¬intact h good w) ≤ μ.prob A + μ.prob E := by
    unfold Law.prob
    rw [← Law.add]
    exact μ.mono fun w => (ind_mono
      (show ¬intact h good w → A w ∨ E w by unfold A E intact; tauto)).trans (ind_or _ _)
  refine c.trans ((add_le_add le_rfl m).trans_eq ?_)
  change μ.prob A + K*vol X * (μ.prob A/low) = (1+K*vol X/low) * μ.prob A
  ring

end Probe
end Gap

end PD3
