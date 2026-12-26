module

public import PD3.ToggleReturn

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


open Alarm
variable (C : Chart 3 N G) {q : ℝ} {s : X → X}

variable {D C} {Y : Finset (I × X)} {f : I → ℝ} {T : ℕ}
    {good : (I → Bool) → Prop}
namespace Window
variable (v : D.Window G l h K low) (a : D.Layout C B J j R r q l s)
  (b : D.Sectioned G N f) (stable : ∀ i, h i = true → good (update D.w i true))
  (t : Y ∈ internal D.truePerm D.P)
  (n : ¬Accept D.C₀.wiring D.p D.P good (D.unmarked \ Y) D.w)

include v a b stable t n in
theorem zero_cycle :
    totalFlow D.C₀.wiring (GateCharge.spatial D.C₀ f) Y D.w = 0 := by
  obtain ⟨_,c⟩ := internal_iff.mp t
  obtain ⟨z,hz⟩ := c.2.1
  have d : 16 * (2*r+1) < N := by
    have := a.scales.atScale a.lev
    have := a.fits
    have := a.inner
    omega
  obtain ⟨u,e⟩ := b.local_form C z.2 d
  have eq (w : I × X) (k : w ∈ Y) :
      row D.C₀.wiring (GateCharge.spatial D.C₀ f) D.w w =
        u (D.truePerm w).2 - u w.2 := by
    obtain ⟨i,x⟩ := w
    have m : G.dist z.2 x ≤ 2*r := v.omitted_local a stable t n hz k
    change GateCharge.spatial D.C₀ f (i,x) (D.truePerm (i,x)) =
      u (D.truePerm (i,x)).2 - u x
    by_cases o : (D.C.edge i).Touch x
    · have j := G.step z.2 _ (v.edges i)
      have g := e i (by rcases o with rfl | rfl <;> omega)
      rcases o with rfl | rfl <;> cases q : D.w i <;>
        simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,truePerm,Circuit.action,
          q,show D.C₀.edge i = D.C.edge i from rfl,(D.C.edge i).ne,(D.C.edge i).ne.symm,g]
    rw [truePerm,D.C₀.fixed _ _ _ o]
    simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed]
  unfold totalFlow
  rw [sum_congr rfl eq,sum_sub_distrib,c.1.sum (fun w => u w.2),sub_self]

include v a b stable in
theorem zero_lost :
    lost D.C₀.wiring D.p D.P good (GateCharge.spatial D.C₀ f) D.w = 0 := by
  refine sum_eq_zero fun Y k => ?_
  by_cases m : Accept D.C₀.wiring D.p D.P good (dead (D.C₀.wiring.perm D.w) D.P \ Y) D.w
  · rw [ind_false (not_not.mpr m),zero_mul]
  rw [v.zero_cycle a b stable k m,abs_zero,mul_zero]

end Window

end Probe
end Gap

end PD3
