module

public import PD3.Survey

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

def bareWork (u : I × X → ℝ) := dissipation D.frozen D.p u

def heatAt (u : I × X → ℝ) (z : I × X) :=
  (joint D.p).E fun w => (u (D.frozen.perm w z) - u z)^2

def bill (u : I × X → ℝ) (x : X) := ∑ i, D.heatAt u (i,x)

variable (u : I × X → ℝ)

theorem heat_nonneg (z) : 0 ≤ D.heatAt u z := (joint D.p).nonneg_E fun _ => sq_nonneg _
theorem bill_nonneg (x) : 0 ≤ D.bill u x := sum_nonneg fun _ _ => D.heat_nonneg u _
theorem bill_sum : ∑ x, D.bill u x = D.bareWork u := by
  unfold bareWork dissipation bill
  rw [sum_comm,Fintype.sum_prod_type]
  rfl

theorem bare_nonneg : 0 ≤ D.bareWork u := Current.work_nonneg ..
theorem heat_lower (i : I) (x : X) (v : I → Bool) :
    (D.p i).mass (v i) * (u ((D.frozen).perm v (i,x)) - u (i,x))^2 ≤
      D.heatAt u (i,x) := by
  let f := fun b : Bool => (u ((D.frozen).perm (fun _ => b) (i,x))-u (i,x))^2
  have e (w : I → Bool) : (u ((D.frozen).perm w (i,x))-u (i,x))^2 = f (w i) := by
    have y : (D.frozen).perm w (i,x) = (D.frozen).perm (fun _ => w i) (i,x) := by
      change D.C₀.perm (blend (D.hiddenBits) D.w w) (i,x) =
        D.C₀.perm (blend (D.hiddenBits) D.w (fun _ => w i)) (i,x)
      simp [Circuit.action,blend]
    rw [y]
  rw [heatAt,e]
  simp_rw [e]
  rw [joint_eval D.p i f]
  exact single_le_sum (f := fun b => (D.p i).mass b*f b)
    (fun b _ => mul_nonneg ((D.p i).nonneg _) (sq_nonneg _)) (mem_univ _)

structure Window (G : Ground X) (l : List I) (h : I → Bool) (K low : ℝ) : Prop
    extends D.toProbe.Window G l h K low

end Survey
end Gap

end PD3
