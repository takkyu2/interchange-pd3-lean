module

public import PD3.PortNear
public import PD3.LocalCirculation

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Canopy
variable {X I : Type} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]
  {G : Ground X} {N B J i j k r R H L : ℕ} (C : Chart 3 N G)
  {O : Finset X} {x y : X}
  {A a b p : ℝ} {E : Bond X → ℝ}

variable {ψ : X → X} {Z : Finset X} {v y' : X}

theorem ray_scale (B r i : ℕ) :
    scale B (i+r) = 16 * width B (B^r) i := by
  unfold scale width
  rw [pow_add]
  ring

theorem width_above (b : 0 < B) (r : 0 < R) (i : ℕ) : R ≤ width B R i :=
  le_trans (by have := base_width (B := B) r; omega : R ≤ factor B*R)
    (Nat.le_mul_of_pos_right _ (pow_pos b i))

def street (G : Ground X) (B k : ℕ) (O : Finset X) (f : X → ℝ) (x : X) :=
  16*pathFactor B^2 * Grid.charge G O f x (reach B k)

omit [Fintype X] in
theorem street_nn (G : Ground X) (B k : ℕ) (O : Finset X) (f : X → ℝ) (x : X) :
    0 ≤ street G B k O f x := mul_nonneg (by positivity) (Grid.charge_nonneg ..)

theorem street_pair (g : RangeOK B N J) (a : Ample B) (m : k+4 ≤ J)
    (u : accessible C B J i (B^r) O Z ψ x) (e : k = i+1+r) (f : X → ℝ)
    (d : G.dist x y ≤ width B (B^r) (i+1))
    (d' : G.dist x y' ≤ width B (B^r) (i+1)) :
    (f (ψ y) - f (ψ y'))^2 ≤ street G B k O f x := by
  have h : scale B k = 16 * width B (B^r) (i+1) := e ▸ ray_scale B r (i+1)
  exact compare_ports C f g a m (scale_fit g.base k) le_rfl
    (port_mono C (u.2 y d) d (by omega)) (port_mono C (u.2 y' d') d' (by omega))

theorem street_link (g : RangeOK B N J) (a : Ample B) (m : k+4 ≤ J)
    (b : 16 ≤ B^r) (v₀ : O ⊆ Z)
    (u : accessible C B J i (B^r) O Z ψ x) (e : k = i+1+r) (f : X → ℝ)
    (d : G.dist x y ≤ width B (B^r) (i+1))
    (dv : G.dist x v ≤ width B (B^r) (i+1)) (vb : ¬blocked C B J (B^r) Z v)
    (hy : y' ∉ O) (c : G.dist v y' ≤ B^r) :
    (f (ψ y) - f y')^2 ≤ 4*street G B k O f x := by
  have h : scale B k = 16 * width B (B^r) (i+1) := by rw [e,ray_scale]
  have bp : 0 < B := by linarith [g.base]
  have w := width_above bp (show 0 < B^r by omega) (i+1)
  let t := width B (B^r) (i+1)
  have z : ¬Alarm.red C B J (B^r) Z v := by
    rintro ⟨j,l,q⟩
    exact vb (blocked_of_atom C rfl l q)
  obtain ⟨p,p₀,p₁⟩ := Alarm.green_site C g z
  have n : p ∉ O := fun t => p₁ (v₀ t)
  have y₀ := mem_ball.mp p₀
  have s₁ : (f (ψ y) - f p)^2 ≤ street G B k O f x :=
    compare_ports C f g a m (scale_fit g.base k) le_rfl (port_mono C (u.2 y d) d (by omega))
      ⟨n,v,by omega,fun z => vb (blocked_weaken C b v₀ z),y₀⟩
  have fit := scale_fit g.base k
  have s₂ : (f p - f y')^2 ≤ street G B k O f x := by
    apply (link C f g a m (r := t) (by unfold t; omega) b
      (x := x) (y := p) ⟨n,v,by unfold t; omega,fun z => vb (blocked_mono C v₀ z),y₀⟩
      (by unfold t; omega : G.dist x v ≤ 2*t) (fun z => vb (blocked_mono C v₀ z)) hy c).trans
    exact mul_le_mul_of_nonneg_left (C.charge_le O f (G.self x).le (by unfold reach radius t; omega))
      (by positivity)
  linarith only [s₁,s₂,sq_nonneg (f (ψ y)-2*f p + f y')]

end Conduct
end Gap

end PD3
