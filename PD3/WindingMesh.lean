module

public import PD3.Fronts

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots Current Grid
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m : ℕ}

open Gap Gap.Probe Gap.Probe.Layout

variable {D : Probe (Indices 3 n s m) (Point 3 n)}
  {B J j R r t : ℕ} {q K low : ℝ}
  {l : List (Indices 3 n s m)} {h : Indices 3 n s m → Bool} {f : Point 3 n → Point 3 n}

theorem primitive_cuts (c : D.C = table n s m) (d : Fin 3) :
    D.primitive (outer n d) (direction d) ∧
    D.primitive (inner n d) (direction d) := by
  unfold primitive
  rw [c]
  exact ⟨⟨fun x => x.val d,fun i => (covariant d i.2.1).1⟩,
    ⟨fun x => raised n (x.val d),fun i => (covariant d i.2.1).2⟩⟩

/-- Three dimensional mesh clocks with either choice of parity.
No fresh randomness is introduced on successive passes through the same schedule. -/
theorem mesh_trace (b : 3 ≤ n) (c : D.C = table n s m)
    (a : D.Layout (chart 3 n (by decide)) B J j R r q l f)
    (v : D.Window (ground 3 n (by decide)) l h K low)
    (e : Moving.Top (n+3) t) (p : fixedPin D (chart 3 n (by decide)) B J R q l)
    (z : D.P.card ≤ (n+3)^2) (d : Fin 3) :
    traceFlow D.bare D.p D.cut (chargeAt n s m d) ^ 2 ≤
      Current.energy D.bare D.p D.cut (mask D.unmarked (chargeAt n s m d)) *
        windingCost (n+3) B j R r t K low := by
  have k := primitive_cuts c d
  have u : chargeAt n s m d = GateCharge.spatial D.C₀ (direction d) := by
    rw [Probe.C₀,c]
    rfl
  rw [u]
  exact a.winding_trace v e p z (areas n d).1 (areas n d).2
    (fun _ i _ j => separation b d i j) k.1 k.2

end MeshLift

end PD3
