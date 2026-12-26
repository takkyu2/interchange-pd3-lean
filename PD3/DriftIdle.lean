module

public import PD3.DriftGrid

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


def damp (a : ℝ) (y : I × X) := fun z => kernel D.bare D.p D.cut D.base a z y

def forcedRow (a : I → ℝ) := GateCharge.forced D.C₀ a D.unmarked D.w 0

def driven (a : I → ℝ) := potential D.bare D.p D.cut (Current.charge (D.forcedRow a))

theorem cut_cases {z : I × X} (d : z.1 ≠ D.i₀) (f : z ∈ D.cut) :
    z ∈ D.unmarked := by
  apply (mem_union.mp f).resolve_left
  obtain ⟨i,x⟩ := z
  exact fun h => d ((in_face ..).mp h).1

theorem dead_harm {u : I × X → ℝ} (h : ∀ z ∈ D.cut, u z = 0)
    {z : I × X} (d : z.1 ≠ D.i₀) (f : z ∈ D.cut) :
    u z = transition D.bare D.p u z := by
  have b (v) : u (D.bare.perm v z) = 0 :=
    h _ (mem_union_right _ (D.bare_closed v (D.cut_cases d f)))
  simp only [h z f,transition,b,Law.const]

namespace Window
variable {D} (v : D.Window G l h K low) (u : I × X → ℝ)
include v

theorem damp_zero {a : ℝ} (p : 0 ≤ a) (y : I × X) :
    ∀ z ∈ D.cut, D.damp a y z = 0 :=
  fun _ e => boundary (D.bare_grounded v.active) p D.base y e

theorem damp_idle {a : ℝ} (p : 0 ≤ a) (y : I × X) :
    D.Idle h (D.damp a y) := by
  apply v.harmonic_idle _ y.1
  intro z d f
  by_cases e : z ∈ D.cut
  · exact D.dead_harm (v.damp_zero p y) d e
  have m := poisson (D.bare_grounded v.active) p D.base y e
  rw [ite_eq_right (mt (D.in_base z).mp d),add_zero,ind_false
    (fun l : z = y => f (congrArg Prod.fst l))] at m
  exact sub_eq_zero.mp m

theorem damp_min {a : ℝ} (p : 0 ≤ a) (y : I × X) (t : ℝ) :
    D.Idle h (fun z => min t (D.damp a y z)) :=
  Idle.map D (v.damp_idle p y) (min t)

theorem forced_skip (a : I → ℝ) (i : I) (x : X)
    (b : ¬((D.C.edge i).Touch x ∧ h i = true)) : D.forcedRow a (i,x) = 0 := by
  have z : (D.truePerm (i,x)).2 = x := by
    by_cases k : (D.C.edge i).Touch x
    · have l : D.w i ≠ true := fun r => b ⟨k,Flags.status (p := low)
        (by rw [← v.rates]; exact v.active) r⟩
      simp [truePerm,Circuit.action,Bool.eq_false_iff.mpr l]
    exact congrArg Prod.snd (D.C₀.fixed D.w i x k)
  have eq : (D.C₀.wiring.perm D.w (i,x)).2 = x := z
  simp [forcedRow,GateCharge.forced,row,GateCharge.spatial,GateCharge.weight,eq,
    GateCharge.signed]

theorem driven_zero (a : I → ℝ) : ∀ z ∈ D.cut, D.driven a z = 0 :=
  potential_zero (D.bare_grounded v.active) _

theorem driven_idle (a : I → ℝ) : D.Idle h (D.driven a) := by
  refine ⟨D.i₀,fun i x e _ b => v.idle_step _ _ _ ?_ b⟩
  by_cases f : (i,x) ∈ D.cut
  · exact D.dead_harm (v.driven_zero a) e f
  apply sub_eq_zero.mp
  unfold driven potential
  rw [green_interior (D.bare_grounded v.active) _ f]
  simp only [drift,row,Current.charge,v.forced_skip a i x b,Law.const]

end Window
end Probe
end Gap

end PD3
