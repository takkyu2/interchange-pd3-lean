module

public import PD3.ArcCross
public import PD3.ConcreteCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap

/-- Extra rows exposed by marked arcs. The chosen starts are
intersected with the actual pins, never introduced as new ones. -/
structure Survey (I X : Type) extends Probe I X where
  starts : Finset (I × X)

namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

abbrev chosen := D.P ∩ D.starts
abbrev hiddenRows := screen D.truePerm D.P D.chosen
abbrev stops := D.P ∪ D.hiddenRows
abbrev hiddenBits := exposed D.C₀.wiring D.hiddenRows
abbrev frozen := freeze D.C₀.wiring D.hiddenBits D.w

omit [Fintype X] in
theorem choice : D.chosen ⊆ D.P := inter_subset_left

omit [Fintype X] in
theorem pinned {z : I × X} (t : z ∈ D.P) : z.1 = D.i₀ := (in_face ..).mp t |>.1

theorem entering {z : I × X} (a : z ∉ D.hiddenRows) (b : D.truePerm z ∈ D.hiddenRows) :
    D.truePerm z ∈ D.chosen := by
  by_cases d : D.truePerm z ∈ D.P
  · rw [← screen_root (π := D.truePerm) D.choice]
    exact mem_inter.mpr ⟨d,b⟩
  exact (a (screen_prev b d D.choice)).elim

theorem hidden_leg (x : X) {k : ℕ} (b : k < Fintype.card I) :
    D.truePerm^[k] (D.i₀,x) ∈ D.hiddenRows ↔ (D.i₀,x) ∈ D.hiddenRows := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : D.truePerm^[k+1] (D.i₀,x) ∉ D.P := by
      intro e
      apply D.no_first _ (Nat.succ_pos _) b
      have z := D.pinned e
      rwa [truePerm,D.C.follow] at z
    rw [iterate_succ_apply'] at a ⊢
    exact (screen_next_iff D.choice a).trans (ih (by omega))

theorem frozen_grounded (a : D.Active) : Grounded D.frozen D.p D.stops :=
  (screen_fiber D.C₀.wiring D.choice D.w).grounded a

theorem frozen_self : D.frozen.perm D.w = D.truePerm :=
  congrArg D.C₀.perm (blend_refl _ _)

theorem frozen_stops (v : I → Bool) {z : I × X} (h : z ∈ D.hiddenRows) :
    D.frozen.perm v z ∈ D.stops := by
  rw [show D.frozen.perm v z = D.truePerm z from fixed_row D.C₀.wiring h D.w v]
  exact screen_next D.choice h

theorem live_open {z : I × X} (e : z ∉ D.hiddenRows) : Live D.truePerm D.P z :=
  of_not_not fun k => e (mem_union_left _ (mem_dead.mpr k))

end Survey
end Gap

end PD3
