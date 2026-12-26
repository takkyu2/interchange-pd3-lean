module

public import PD3.PowerAbsorb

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

variable {ρ} (q : ∀ i, 0 ≤ ρ i)
include q

theorem radial_one {C : Finset S} (h : C ∈ internal (c.perm w) P) :
    signed c P ρ g w ^ e * (selected c p P good (dead (c.perm w) P \ C) w *
      pair ρ (closedFlow c P g w) (flow c g w C)) ≤
      radial c P ρ g p good e (dead (c.perm w) P \ C) w *
        pair ρ (closedFlow c P g w - flow c g w C) (flow c g w C) +
      (3*e+1)*(2*(signed c P ρ g w+cycles c P ρ g w))^e * cycleSize c ρ g w C := by
  rw [radial,removed_vector c P g w h,pair_diff,selected]
  by_cases a : Accept c p P good (dead (c.perm w) P \ C) w
  · rw [ind_true a,one_mul,one_mul]
    exact contact_lower e (signed_pos c P g w q) (qpos q _) (pair_sq q _ _)
      (quad_diff ..) (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (cycle_le c P g w q h)) (by norm_num)) (qpos q _)
  have x := signed_pos c P g w q
  have y := cycles_pos c P g w q
  have z : 0 ≤ cycleSize c ρ g w C := qpos q _
  rw [ind_false a,zero_mul,zero_mul,mul_zero,zero_mul,zero_add]
  positivity

theorem radial_sum :
    signed c P ρ g w ^ e * retainedDot c P ρ g w p good ≤
      restoredDot c P ρ g w p good e +
        (3*e+1)*(2*(signed c P ρ g w + cycles c P ρ g w))^e * cycles c P ρ g w := by
  unfold retainedDot restoredDot
  conv_rhs => rhs; rhs; unfold cycles
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun C h => radial_one c P g w p good e q h

end Current.Moment

end PD3
