module

public import PD3.ResolReach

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


open Current.Resol

def ray (h : I → Bool) (β : ℝ) (f : I → ℝ) (φ : X → ℝ) (z x : I × X) :=
  D.jump h β z x * transition D.bare D.p
    (fun y => D.test f φ x y * D.jump h β y z) x

def flash (h : I → Bool) (β : ℝ) (f : I → ℝ) (φ : X → ℝ) (z : I × X) :=
  ∑ x ∈ D.events h, D.ray h β f φ z x

def slopeField (h : I → Bool) (β : ℝ) (f : I → ℝ) (φ : X → ℝ) :=
  slope D.bare D.p D.cut (D.events h) β (D.test f φ)

namespace Window

variable {D} {D' : Probe I X} {h' : I → Bool} {β ε : ℝ} {x y z : I × X}
  {f : I → ℝ} {T : ℕ}
  (v : D.Window G l h K low) (C : Chart 3 N G) (p : 0 < β)
include v

theorem inactive_charge {w : I → Bool} (m : 0 < (joint D.p).mass w)
    (f : I → ℝ) (φ : X → ℝ) (q : x ∉ D.events h) :
    D.test f φ x (D.bare.perm w x) = 0 := by
  rw [D.test_row]
  have a : row D.bare (GateCharge.spatial D.C₀ f) w x = 0 :=
    by_contra fun j => q (mem_union_right _ ((D.in_slit ..).mpr
      ⟨mem_univ _,v.moving_port m x j⟩))
  exact mul_eq_zero_of_left a _

theorem flash_route (β : ℝ) (f : I → ℝ) (φ : X → ℝ) (z : I × X) :
    D.flash h β f φ z =
      β^2 * route D.bare D.p D.cut (D.events h) β z (D.test f φ) := by
  have a : D.flash h β f φ z = ∑ x, D.ray h β f φ z x := by
    refine sum_subset (subset_univ _) fun x _ j => ?_
    have t := (joint D.p).congr_on (f := fun w =>
      D.test f φ x (D.bare.perm w x) * D.jump h β (D.bare.perm w x) z)
      (g := fun _ => 0) (fun w e => by rw [v.inactive_charge e f φ j,zero_mul])
    rw [ray,transition,t,Law.const,mul_zero]
  rw [a,route,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [ray,transition,jump]
  simp only [jump,res,mul_left_comm (D.test _ _ _ _) β,Law.const_mul]
  ring

theorem slope_flash (β : ℝ) (f : I → ℝ) (φ : X → ℝ) :
    β * D.slopeField h β f φ = ∑ z ∈ D.events h, D.flash h β f φ z := by
  simp only [v.flash_route,slopeField,Resol.slope,← mul_sum,pow_two,mul_assoc]

theorem flash_gauge {η : X → X → ℝ} (β : ℝ) (f : I → ℝ) (φ : X → ℝ)
    (u : X → X → ℝ) (e : ∀ i z, f i * (φ (D.C.edge i).x - η (D.C.edge i).x z) =
      u z (D.C.edge i).y - u z (D.C.edge i).x) (z : I × X) (n : 0 ≤ β) :
    D.flash h β f φ z = D.flash h β f (fun y => η y z.2) z := by
  rw [v.flash_route,v.flash_route,← gauge (D.bare_grounded v.active) n _ z
    (fun y => u z.2 y.2)]
  unfold route
  congr 1
  refine sum_congr rfl fun x _ => congrArg (_ * ·) ((joint D.p).congr_on fun w q => ?_)
  dsimp only
  rw [v.gate_gauge f φ u e q x z,D.test_row]
  unfold gateValue
  split
  · next k => simp [GateCharge.spatial,GateCharge.weight,GateCharge.signed,k]
  rfl


theorem ray_bound (φ : X → ℝ) {M : ℝ} (e : 0 ≤ M) (p : 0 < β)
    (b : ∀ i, |f i| ≤ 1)
    (t : ∀ u, 0 < (joint D.p).mass u → (D.C.edge x.1).Touch x.2 → |φ (D.C.edge x.1).x| * D.jump h β (D.bare.perm u x) z ≤ M) :
    |D.ray h β f φ z x| ≤ D.jump h β z x * M := by
  rw [ray,abs_mul,abs_of_nonneg (v.jump_nn p z x)]
  apply mul_le_mul_of_nonneg_left _ (v.jump_nn p z x)
  refine (abs_average _ _).trans (((joint D.p).mono_on (g := fun _ => M)
    fun u q => ?_).trans_eq (Law.const ..))
  dsimp only
  rw [D.test_row]
  by_cases a : row D.bare (GateCharge.spatial D.C₀ f) u x = 0
  · unfold row at a
    rwa [a,zero_mul,zero_mul,abs_zero]
  rw [mul_assoc,abs_mul,abs_mul,abs_of_nonneg (v.jump_nn p _ _)]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (v.jump_nn p _ _))
    ((D.spatial_bound f _ _).trans (b _))).trans (t _ q (v.moving_port q x a).1)



variable (d : 0 < T) (b : ∀ i, |f i| ≤ 1)
include d p b

theorem ray_unit (w : z ∈ D.events h) (a : X) (x : I × X) :
    |D.ray h β f (Tent.weight G T a) z x| ≤ D.jump h β z x := by
  simpa using v.ray_bound (x := x) (z := z) (Tent.weight G T a) zero_le_one p b
    (fun _ _ _ => (mul_le_of_le_one_left (v.jump_nn p _ _) (tent_unit G d a _)).trans
      (v.jump_le p w _))

include C in
theorem ray_far (w : z ∈ D.events h) (a : X) (t : tight β ε H)
    (j : x ∈ D.events h) (e : H ≤ G.dist z.2 x.2) :
    |D.ray h β f (Tent.weight G T a) z x| ≤ ε :=
  (v.ray_unit p d b w a x).trans (v.jump_tail C p j t e)


end Window
end Probe
end Gap

end PD3
