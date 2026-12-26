module

public import PD3.PowerRadial

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S G : Type} [DecidableEq S] [Fintype S] [DecidableEq G] [Fintype G]
  {ι : Type} [Fintype ι] (c : Wiring S G) (P : Finset S)
  (ρ : ι → ℝ) (g : ι → S → S → ℝ) (w : G → Bool)
variable (p : G → Law Bool) (good : (G → Bool) → Prop) (e : ℕ)

def retainedDot := ∑ C ∈ internal (c.perm w) P,
  selected c p P good (dead (c.perm w) P \ C) w *
    pair ρ (closedFlow c P g w) (flow c g w C)

theorem kept_scalar (f : S → S → ℝ) :
    deadFlow c P f w ^ 2 ≤
    (∑ C ∈ internal (c.perm w) P, selected c p P good (dead (c.perm w) P \ C) w *
      deadFlow c P f w * totalFlow c f C w) +
    deadFlow c P f w ^ 2 / 4 + lost c p P good f w ^ 2 := by
  have v := lost_cross c p P good f w
  have z : cutPrice c P (selected c p P good) f w +
      omittedCross c P (selected c p P good) f w =
      deadFlow c P f w ^ 2 -
      ∑ C ∈ internal (c.perm w) P, selected c p P good (dead (c.perm w) P \ C) w *
        deadFlow c P f w * totalFlow c f C w := by
    have a : (∑ C ∈ internal (c.perm w) P, totalFlow c f C w) = deadFlow c P f w :=
      internal_sum _ _ _
    unfold cutPrice omittedCross
    rw [_root_.sq,← a,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    rw [a]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [v,z]

theorem kept_upper (q : ∀ i, 0 ≤ ρ i) :
    signed c P ρ g w ≤ retainedDot c P ρ g w p good +
      signed c P ρ g w / 4 + omitted c P ρ g w p good := by
  have t := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (kept_scalar c P w p good (g i)) (q i)
  simp only [mul_add,sum_add_distrib,mul_sum,div_eq_mul_inv] at t
  refine t.trans_eq ?_
  rw [div_eq_mul_inv]
  congr 2
  · unfold retainedDot pair
    rw [sum_comm]
    exact sum_congr rfl fun C _ => by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [deadFlow,closedFlow,flow]; ring
  rw [signed,quad,sum_mul]
  exact sum_congr rfl fun i _ => (mul_assoc ..).symm

end Current.Moment

end PD3
