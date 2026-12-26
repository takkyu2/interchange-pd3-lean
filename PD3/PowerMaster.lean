module

public import PD3.PowerOverall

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

theorem moment_bound {M : (G → Bool) → ℝ}
    (q : ∀ i, 0 ≤ ρ i) (a : ∀ i, Conserved c (g i))
    (m : ∀ w, 0 < (joint p).mass w → 0 ≤ M w)
    (u : ∀ w, 0 < (joint p).mass w → ∀ A ⊆ P, A.card ≤ e →
      conditional c P ρ g w p A ≤ M w) :
    (joint p).E (fun w => total c P ρ g w ^ (e+1)) ≤ master e *
      ((joint p).E (fun w => diagonal c P ρ g w e) +
        (joint p).E (fun w => remainder c P ρ g w p good e M)) := by
  let μ := joint p
  have y := μ.mono fun w => split_total c P g w e q
  simp only [Law.add,Law.const_mul] at y
  have cy := y.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (interaction_bound c P g p good e q a m u) (splitFactor_pos _)))
  have z := μ.mono fun w => triple_power e (signed_pos c P g w q)
    (cycles_pos c P g w q) (arcs_pos c P g w q)
  rw [Law.const_mul,Law.add,Law.add] at z
  have r := (signed_moment c P g p good e q a).trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (μ.nonneg_E (fun w => pow_nonneg (arcs_pos c P g w q) (e+1))))
      (mul_nonneg (by norm_num) (returnPower_pos _)))
    (mul_le_mul_of_nonneg_left (μ.mono_on
      (fun w h => trace_le c P g w p good e q (m w h))) (by norm_num)))
  have l : 0 ≤ μ.E (fun w => remainder c P ρ g w p good e M) := by
    rw [← μ.const 0]
    exact μ.mono_on fun w h => remainder_nn c P g w p good e q (m w h)
  exact compose e (μ.nonneg_E (fun w => diagonal_pos c P g w q e)) l z cy r

end Current.Moment

end PD3
