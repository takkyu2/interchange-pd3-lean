module

public import PD3.TopLevel
public import PD3.Extension
public import PD3.ResolventPath
public import PD3.ForcedCharge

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


/-- Only the gates incident with a pin-free cycle are exposed. In particular
the first arc at D.x is not frozen here. -/
abbrev locked := exposed D.C₀.wiring D.unmarked
abbrev bare := freeze D.C₀.wiring D.locked D.w
def base := face D.i₀ (univ : Finset X)

theorem in_base (z : I × X) : z ∈ D.base ↔ z.1 = D.i₀ := by
  obtain ⟨i,x⟩ := z
  simp [base]

theorem actual_clear : Current.Clear D.truePerm D.cut :=
  (all_iff (published_all _ _)).mpr rfl

theorem bare_self : D.bare.perm D.w = D.truePerm :=
  congrArg D.C₀.perm (blend_refl _ _)

theorem bare_grounded (a : D.Active) : Grounded D.bare D.p D.cut := by
  apply Grounded.of_clear a
  rw [D.bare_self]
  exact D.actual_clear

theorem bare_closed (v : I → Bool) {z : I × X} (h : z ∈ D.unmarked) :
    D.bare.perm v z ∈ D.unmarked := by
  rw [show D.bare.perm v z = D.truePerm z from fixed_row D.C₀.wiring h D.w v]
  exact (dead_closed ..).mpr h

theorem same_dead (y : I × X) (k : ℕ) :
    D.truePerm^[k] y ∈ D.unmarked ↔ y ∈ D.unmarked := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',dead_closed]; exact ih

def bareWork (u : I × X → ℝ) := dissipation D.bare D.p u

def heatAt (u : I × X → ℝ) (z : I × X) :=
  (joint D.p).E fun w => (u (D.bare.perm w z) - u z)^2

def bill (u : I × X → ℝ) (x : X) := ∑ i, D.heatAt u (i,x)

/-- Values are transported unchanged except at a candidate, the
period boundary or the designated source time. -/
def Idle (h : I → Bool) (u : I × X → ℝ) :=
  ∃ i₁ : I, ∀ i x, i ≠ D.i₀ → i ≠ i₁ →
    ¬((D.C.edge i).Touch x ∧ h i = true) → D.stepDiff u (i,x) = 0

omit [Fintype X] in
theorem Idle.map {u : I × X → ℝ} (a : D.Idle h u) (f : ℝ → ℝ) :
    D.Idle h (f ∘ u) := by
  obtain ⟨i,w⟩ := a
  exact ⟨i,fun j x l m t => sub_eq_zero.mpr (congrArg f (sub_eq_zero.mp (w _ _ l m t)))⟩

variable (u : I × X → ℝ)

theorem heat_nonneg (z) : 0 ≤ D.heatAt u z := (joint D.p).nonneg_E fun _ => sq_nonneg _
theorem bill_nonneg (x) : 0 ≤ D.bill u x := sum_nonneg fun _ _ => D.heat_nonneg u _
theorem bill_sum : ∑ x, D.bill u x = D.bareWork u := by
  unfold bareWork dissipation bill
  rw [sum_comm,Fintype.sum_prod_type]
  rfl

theorem bare_nonneg : 0 ≤ D.bareWork u := Current.work_nonneg ..
theorem heat_lower (i : I) (x : X) (v : I → Bool) :
    (D.p i).mass (v i) * (u ((D.bare).perm v (i,x)) - u (i,x))^2 ≤
      D.heatAt u (i,x) := by
  let f := fun b : Bool => (u ((D.bare).perm (fun _ => b) (i,x))-u (i,x))^2
  have e (w : I → Bool) : (u ((D.bare).perm w (i,x))-u (i,x))^2 = f (w i) := by
    have y : (D.bare).perm w (i,x) = (D.bare).perm (fun _ => w i) (i,x) := by
      change D.C₀.perm (blend (D.locked) D.w w) (i,x) =
        D.C₀.perm (blend (D.locked) D.w (fun _ => w i)) (i,x)
      simp [Circuit.action,blend]
    rw [y]
  rw [heatAt,e]
  simp_rw [e]
  rw [joint_eval D.p i f]
  exact single_le_sum (f := fun b => (D.p i).mass b*f b)
    (fun b _ => mul_nonneg ((D.p i).nonneg _) (sq_nonneg _)) (mem_univ _)


end Probe
end Gap

end PD3
