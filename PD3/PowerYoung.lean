module

public import PD3.PowerDemand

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
variable (n : ℕ)

theorem young (e : ℕ) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    x^e*y ≤ x^(e+1)+y^(e+1) := by
  rw [pow_succ,pow_succ]
  rcases le_total x y with h|h
  · exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a h e) b)
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (pow_nonneg a e)) (by positivity)

variable {ρ} (q : ∀ i, 0 ≤ ρ i)
include q

theorem billMoment_le :
    tolerance e n * billMoment c P ρ g w p good e ≤
      demand c P ρ g w p good e n ^ (e+1) + 2 * total c P ρ g w ^ (e+1) := by
  have v := total_pos c P g w q
  have a : tolerance e n * need c P ρ g w p good e - total c P ρ g w ≤
      demand c P ρ g w p good e n := le_max_right ..
  have b := mul_le_mul_of_nonneg_left a (pow_nonneg v e)
  have d := young e v (demand_pos c P ρ g w p good e n)
  rw [billMoment,pow_succ (total ..)]
  rw [pow_succ (total ..)] at d
  linarith only [b,d]

omit [Fintype G] in
theorem diagonal_total :
    diagonal c P ρ g w e ≤ total c P ρ g w ^ (e+1) := by
  refine (add_le_add (diagonal_le (internal (c.perm w) P) (cycleSize c ρ g w) e
    (fun _ _ => qpos q _)) (diagonal_le P (arcSize c P ρ g w) e
    (fun _ _ => qpos q _))).trans ?_
  have a := total_pos c P g w q
  have y := cycles_pos c P g w q
  have z := arcs_pos c P g w q
  have x := signed_pos c P g w q
  change cycles c P ρ g w ^ (e+1) + arcs c P ρ g w ^ (e+1) ≤ _
  rw [pow_succ,pow_succ,pow_succ]
  have d : arcs c P ρ g w ≤ total c P ρ g w := le_add_of_nonneg_left (add_nonneg x y)
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ y (cycles_vs_total c P g w q) _) y)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ z d _) z)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_left x) le_rfl) (pow_nonneg a _)

end Current.Moment

end PD3
