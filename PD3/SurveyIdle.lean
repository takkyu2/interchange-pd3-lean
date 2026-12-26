module

public import PD3.SurveyGrid

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route Toth34.Grid
namespace Gap
namespace Survey
open Current Current.Damped Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Survey I X) {G : Ground X} {N B J j r H R : ℕ}
  {low K : ℝ} {h : I → Bool} {l m : List I}

def forcedRow (a : I → ℝ) := GateCharge.forced D.C₀ a D.hiddenRows D.w 0

def driven (a : I → ℝ) := potential D.frozen D.p D.stops (Current.charge (D.forcedRow a))

theorem dead_harm {u : I × X → ℝ} (h : ∀ z ∈ D.stops, u z = 0)
    {z : I × X} (d : z.1 ≠ D.i₀) (f : z ∈ D.stops) :
    u z = transition D.frozen D.p u z := by
  have b (v) : u (D.frozen.perm v z) = 0 :=
    h _ (D.frozen_stops v ((mem_union.mp f).resolve_left fun m => d (D.pinned m)))
  simp only [h z f,transition,b,Law.const]

namespace Window
variable {D} (v : D.Window G l h K low)
include v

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

theorem driven_zero (a : I → ℝ) : ∀ z ∈ D.stops, D.driven a z = 0 :=
  potential_zero (D.frozen_grounded v.active) _

theorem driven_idle (a : I → ℝ) : D.Idle h (D.driven a) := by
  refine ⟨D.i₀,fun i x e _ b => v.idle_step _ _ _ ?_ b⟩
  by_cases f : (i,x) ∈ D.stops
  · exact D.dead_harm (v.driven_zero a) e f
  apply sub_eq_zero.mp
  unfold driven potential
  rw [green_interior (D.frozen_grounded v.active) _ f]
  simp only [drift,row,Current.charge,v.forced_skip a i x b,Law.const]

end Window

end Survey
end Gap

end PD3
