module

public import PD3.ScreenCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current

variable {S G : Type*} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {π τ : Equiv.Perm S} {P U A : Finset S} {x y : S}
  {c : Wiring S G} {p : G → Law Bool} {w v : G → Bool} {g : S → S → ℝ}

def reveal (c : Wiring S G) (P A : Finset S) (w : G → Bool) :=
  let U := screen (c.perm w) P A
  (dead (c.perm w) P,U,blend (exposed c U) w (fun _ => false))

theorem screen_fiber (c : Wiring S G) (d : A ⊆ P) (w : G → Bool) :
    let U := screen (c.perm w) P A
    Fiber c (reveal c P A) w (exposed c U) (P ∪ U) := by
  intro U v
  have k (a : ∀ i ∈ exposed c U, v i = w i) (z : S) (hz : z ∈ U) :
      c.perm w z = c.perm v z :=
    output_eq c z w v fun i h => (a i ((exposed_iff ..).mpr ⟨z,hz,h⟩)).symm
  simp only [reveal,Prod.mk.injEq]
  constructor
  · rintro ⟨e,r,f⟩
    rw [r] at f
    have a : ∀ i ∈ exposed c U, v i = w i :=
      fun i hi => by simpa [blend,U,show i ∈ exposed c (screen (c.perm w) P A) from hi] using congrFun f i
    exact ⟨a,(screen_clear d (k a)).mpr e⟩
  rintro ⟨a,r⟩
  have e := (screen_clear d (k a)).mp r
  have s : screen (c.perm v) P A = U := by
    unfold U screen
    rw [e]
    exact congrArg _ (biUnion_congr rfl fun x hx =>
      (inputs_eq (pin_live _ (d hx)) (fun z hz => k a z (screen_inputs hx hz))).2.2)
  exact ⟨e,s,by rw [s]; exact blend_of_agree a _⟩

end Current

end PD3
