module

public import PD3.Receipt

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Current Splice Two
namespace Marks
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X] {α β g : Equiv.Perm X}

omit [Fintype X] in
theorem relabel_mem (x : I → X) (y : X) (g : Equiv.Perm X) :
    g y ∈ pins (g ∘ x) ↔ y ∈ pins x := by
  simp [pins,g.injective.eq_iff]

theorem relabel_lag (h : Semiconj g α β) (x : I → X) (i : I) :
    lag β (pins (g ∘ x)) ((g ∘ x) i) = lag α (pins x) (x i) := by
  have t (j : ℕ) : j ≤ lag β (pins (g ∘ x)) ((g ∘ x) i) ↔ j ≤ lag α (pins x) (x i) := by
    rw [no_pin (pinned _ _),no_pin (pinned _ _)]
    simp only [comp_apply,← (h.iterate_right _).eq,relabel_mem]
  exact le_antisymm ((t _).mp le_rfl) ((t _).mpr le_rfl)

theorem relabel_roster (h : Semiconj g α β) (x : I → X) (r : ℕ) :
    roster β (g ∘ x) r = roster α x r := by
  ext i
  rw [mem_roster,mem_roster,relabel_lag h]

theorem relabel_order (h : Semiconj g α β) (x : I → X) :
    order β (g ∘ x) = order α x := by
  by_cases a : Injective x
  · have b := g.injective.comp a
    apply (has_next β b).unique (order_next _ b)
    intro i
    rw [Current.tip,relabel_lag h]
    simp only [comp_apply,← h.eq,← (h.iterate_right _).eq]
    exact congrArg g (order_next α a i)
  have e : ¬Injective (g ∘ x) := fun v => a (fun _ _ l => v (congrArg g l))
  rw [order,order,dite_eq_right a,dite_eq_right e]

theorem relabel_receipt (h : Semiconj g α β) (x : I → X) (v : X → X → ℝ) :
    receipt β (g ∘ x) v = receipt α x (fun i j => v (g i) (g j)) := by
  funext i
  rw [receipt,receipt,relabel_order h,outgoing,outgoing,reward,reward,relabel_lag h]
  simp only [paid,flow,comp_apply,← (h.iterate_right _).eq,← h.eq]

omit [DecidableEq X] in
theorem relabel_batch [DecidableEq I] [Nonempty X] (g : Equiv.Perm X) (F : (I → X) → ℝ) :
    (batch I X).E (fun x => F (g ∘ x)) = (batch I X).E F := by
  unfold Law.E
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl I) g)
  intro x
  rfl

end Marks

end PD3
