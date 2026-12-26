module

public import PD3.CutBall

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



omit [Fintype X] in
theorem test_row (f : I → ℝ) (a : X → ℝ) (z y : I × X) :
    D.test f a z y = GateCharge.spatial D.C₀ f z y * a (D.C.edge z.1).x := by
  simp only [test,GateCharge.spatial,GateCharge.weight,GateCharge.signed,weightedField]
  split_ifs <;> simp

omit [Fintype X] in
theorem spatial_bound (f : I → ℝ) (z y : I × X) :
    |GateCharge.spatial D.C₀ f z y| ≤ |f z.1| := by
  simp only [GateCharge.spatial,GateCharge.weight,GateCharge.signed]
  split_ifs <;> simp

namespace Window
variable {D} (v : D.Window G l h K low) {w : I → Bool} {f : I → ℝ}
include v

theorem moving_port (p : 0 < (joint D.p).mass w) (z : I × X)
    (d : row D.bare (GateCharge.spatial D.C₀ f) w z ≠ 0) :
    (D.C.edge z.1).Touch z.2 ∧ h z.1 = true := by
  obtain ⟨i,x⟩ := z
  change GateCharge.spatial D.C₀ f (i,x) (D.C₀.perm (blend D.locked D.w w) (i,x)) ≠ 0 at d
  by_cases b : (D.C.edge i).Touch x
  · refine ⟨b,v.active_blend p i ?_⟩
    by_contra g
    exact d (by simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,
      Circuit.action,Bool.eq_false_iff.mpr g])
  rw [D.C₀.fixed _ _ _ b] at d
  exact False.elim (d (by simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed]))

theorem in_support (p : 0 < (joint D.p).mass w) (z : I × X) (x : X)
    (k R : ℕ) (t : k < R)
    (d : row D.bare (D.test f (Tent.layer G k x)) w z ≠ 0) :
    z ∈ D.slit h (ball G x R) ∧ G.dist x (D.C.edge z.1).x ≤ k := by
  rw [row,D.test_row] at d
  have e := v.moving_port (f := f) p z (left_ne_zero_of_mul d)
  have a : G.dist x (D.C.edge z.1).x ≤ k := by
    by_contra w
    exact d (by simp [Tent.layer,w])
  rw [D.in_slit,mem_ball]
  refine ⟨⟨?_,e⟩,a⟩
  have := G.step x _ (v.edges z.1)
  rcases e.1 with q|q <;> rw [q] <;> omega
end Window

end Probe
end Gap

end PD3
