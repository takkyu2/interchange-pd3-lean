module

public import PD3.ResolMean
public import PD3.ResolBarrier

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

def jump (h : I → Bool) (β : ℝ) (x z : I × X) := β * D.res h β x z

def near (G : Ground X) (a : X) (H : ℕ) (h : I → Bool) (D' : Probe I X) (h' : I → Bool) :=
  ∀ x : I × X, G.dist a x.2 ≤ H →
    agree D.bare D.p D.cut (D.events h) D'.bare D'.p D'.cut (D'.events h') x

def tight (β ε : ℝ) (H : ℕ) := 0 ≤ ε ∧ 1 ≤ (1+β)^H*ε

namespace Window

variable {D} {D' : Probe I X} {h' : I → Bool} {β ε : ℝ} {x y z : I × X}
  {f : I → ℝ} {T : ℕ}
  (v : D.Window G l h K low) (C : Chart 3 N G) (p : 0 < β)
include v

theorem lift_dist (u : X → ℕ) (j : ∀ a b, G.dist a b ≤ 1 → u a ≤ u b + 1)
    (x : I × X) (w : I → Bool) (d : 0 < (joint D.p).mass w) :
    u x.2 ≤ u (D.bare.perm w x).2 + if x ∈ D.events h then 1 else 0 := by
  rcases v.motion d x with a|⟨b,_⟩
  · rw [a]
    exact Nat.le_add_right ..
  rw [ite_eq_left b]
  exact j _ _ (v.gate_step d x (M := 0) (η := fun _ _ => 0) le_rfl
    (by simp [tame])).1

include p

theorem jump_nn (x z : I × X) : 0 ≤ D.jump h β x z :=
  mul_nonneg p.le (nonneg (D.bare_grounded v.active) p.le _ _ _)

theorem jump_le (w : z ∈ D.events h) (x : I × X) : D.jump h β x z ≤ 1 :=
  active_bound (D.bare_grounded v.active) p w x

theorem jump_sum (x : I × X) : ∑ z ∈ D.events h, D.jump h β x z ≤ 1 := by
  simp only [jump,← mul_sum]
  exact row_mass (D.bare_grounded v.active) p.le _ _

include C

theorem jump_decay (w : z ∈ D.events h) (x : I × X) :
    (1+β)^G.dist x.2 z.2 * D.jump h β x z ≤ 1 := by
  refine decay (D.bare_grounded v.active) p w (fun y => G.dist y.2 z.2) (G.self _)
    (v.lift_dist (fun a => G.dist a z.2) (fun a b t => ?_)) x
  exact (C.triangle t (le_refl (G.dist b z.2))).trans (by omega)

theorem jump_tail (w : z ∈ D.events h) (t : tight β ε H) (q : H ≤ G.dist x.2 z.2) :
    D.jump h β x z ≤ ε := by
  apply le_of_mul_le_mul_left _ (show 0 < (1+β)^G.dist x.2 z.2 by positivity)
  exact (v.jump_decay C p w x).trans (t.2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) q) t.1))

theorem jump_lip (w : z ∈ D.events h) (x : I × X) :
    ((G.dist x.2 z.2:ℝ) + 1) * D.jump h β x z ≤ β⁻¹ + 1 := by
  have a : (G.dist x.2 z.2:ℝ)*β ≤ (1+β)^G.dist x.2 z.2 :=
    (le_add_of_nonneg_left zero_le_one).trans (one_add_mul_le_pow (by linarith) _)
  rw [add_mul,one_mul]
  refine add_le_add ?_ (v.jump_le p w x)
  rw [← one_div,le_div_iff₀ p,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right a (v.jump_nn p x z)).trans (v.jump_decay C p w x)


theorem jump_same (v' : D'.Window G l h' K low) (w : z ∈ D.events h)
    (w' : z ∈ D'.events h') (a : X) (d : D.near G a (2*H+1) h D' h')
    (t : tight β ε H) (q : G.dist a x.2 ≤ H+1) :
    |D.jump h β x z - D'.jump h' β x z| ≤ ε := by
  let W := fun y => 2*H+1 - G.dist a y
  have s (y b) (u : G.dist y b ≤ 1) : W y ≤ W b + 1 := by
    have := C.triangle (le_refl (G.dist a y)) u
    unfold W
    omega
  have k := Resol.compare (D.bare_grounded v.active) p (D'.bare_grounded v'.active)
    w w' (fun x => W x.2) (v.lift_dist W s)
    (fun y k => d y (by unfold W at k; omega)) x
  unfold jump
  rw [← mul_sub,abs_mul,abs_of_pos p]
  apply le_of_mul_le_mul_left _ (show 0 < (1+β)^W x.2 by positivity)
  exact k.trans (t.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by linarith) (show H ≤ W x.2 by unfold W; omega)) t.1))


end Window
end Probe
end Gap

end PD3
