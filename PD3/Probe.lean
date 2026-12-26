module

public import PD3.GapFrame

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
open Toth34 Toth34.Readers
namespace PD3

open Toth34.Route Toth34.Grid
namespace Gap

/-- Data of the single actual observation. A consists of the external
pins. B is the neighborhood, not the set of unmarked cycles. -/
structure Probe (I X : Type) where
  C : Schedule I X
  p : I → Law Bool
  A : Finset X
  B : Finset X
  x : X
  w : I → Bool

namespace Probe
variable {I X : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]
  (D : Probe I X)

abbrev C₀ := D.C.circuit
abbrev i₀ := D.C₀.first
abbrev y := root D.C D.x
abbrev z := tip D.C D.A D.B D.x D.w
abbrev P := pins D.C D.A D.x
abbrev Q := stop D.C D.A D.B D.x
abbrev unmarked := dead (D.C₀.perm D.w) D.P
abbrev read := explored D.C D.A D.B D.x D.w
abbrev cut := D.P ∪ D.unmarked
abbrev bits := Current.exposed D.C₀.wiring D.read
abbrev net := Current.freeze D.C₀.wiring D.bits D.w

def h := Current.hit D.net D.p D.cut D.y

def h₀ (x : X) := D.h (D.i₀,x)

def e (z : I × X) := (joint D.p).E fun v => (D.h (D.net.perm v z) - D.h z)^2

def setting (b : Bool) := blend D.bits D.w (fun _ => b)

def perm (b : Bool) := D.C₀.perm (D.setting b)

def Active := 0 < (joint D.p).mass D.w

theorem grounded (a : D.Active) : Current.Grounded D.net D.p D.cut :=
  Current.residual_grounded (mem_union_left _ (start D.C D.A D.x)) a D.P D.C₀.wiring

theorem h_unit (a : D.Active) : UnitVal D.h :=
  Current.hit_mem (D.grounded a) D.y

theorem e_nonneg (v : I × X) : 0 ≤ D.e v :=
  (joint D.p).nonneg_E fun _ => sq_nonneg _

theorem total_e (a : D.Active) : ∑ z, D.e z ≤ 2 := by
  have l := Current.hit_dissipation (D.grounded a) D.y zero_le_one
  have b (u) : min 1 (Current.hit D.net D.p D.cut D.y u) = D.h u :=
    min_eq_right (D.h_unit a u).2
  simp only [b,mul_one] at l
  exact l

theorem fixed {u} (b : u ∈ D.read) (v : I → Bool) :
    D.net.perm v u = D.C₀.perm D.w u :=
  Current.fixed_row D.C₀.wiring b D.w v

theorem bypass (v : I → Bool) {u : I × X} (b : D.net.perm v u ∈ D.read)
    (n : D.net.perm v u ≠ D.y) : u ∈ D.read := by
  have r := Current.read_prev (π := D.C₀.perm D.w) (P := D.P) (U := D.Q) (x := D.y)
    (y := (D.C₀.perm D.w).symm (D.net.perm v u)) (by rw [Equiv.apply_symm_apply]; exact b)
    (by rw [Equiv.apply_symm_apply]; exact n)
  have k := (D.net.perm v).injective ((D.fixed r v).trans (Equiv.apply_symm_apply ..))
  exact k ▸ r

theorem dead_zero (a : D.Active) {u : I × X} (b : u ∈ D.unmarked) : D.h u = 0 := by
  have d : u ≠ D.y := fun k => disjoint_left.mp (dead_disjoint ..)
    (start D.C D.A D.x) (k ▸ b)
  exact (Current.hit_pin (D.grounded a) D.y (mem_union_right D.P b)).trans (ind_false d)

theorem harm (a : D.Active) {u : I × X} (d : u.1 ≠ D.i₀) :
    D.h u = Current.transition D.net D.p D.h u := by
  by_cases b : u ∈ D.unmarked
  · have t (v : I → Bool) : D.h (D.net.perm v u) = 0 := by
      rw [D.fixed (mem_union_left _ b)]
      exact D.dead_zero a ((dead_closed ..).mpr b)
    simp only [D.dead_zero a b,Current.transition,t,Law.const]
  have g : u ∉ D.P := by
    obtain ⟨i,x⟩ := u
    simp only [P,pins,in_face]
    exact fun f => d f.1
  exact Current.hit_free D.net D.p D.y (mt mem_union.mp (not_or.mpr ⟨g,b⟩))

theorem row_mean (u : I × X) (g : I × X → ℝ) :
    (joint D.p).E (fun v => g (D.net.perm v u)) =
    (1-(D.p u.1).mass true)*g (D.perm false u) +
      (D.p u.1).mass true*g (D.perm true u) := by
  have r (v : I → Bool) : D.net.perm v u = D.perm (v u.1) u := by
    obtain ⟨i,x⟩ := u
    change D.C₀.perm (blend D.bits D.w v) (i,x) = D.C₀.perm (D.setting (v i)) (i,x)
    simp [Circuit.action,setting,blend]
  simp only [r]
  rw [joint_eval D.p u.1 (fun b => g (D.perm b u)),Law.E,Fintype.sum_bool]
  rw [show 1 - (D.p u.1).mass true = (D.p u.1).mass false by
    linarith only [(D.p u.1).bool_norm]]
  exact add_comm ..

end Probe
end Gap

end PD3
