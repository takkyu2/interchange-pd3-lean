module

public import PD3.PowerOther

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

/-- The remaining arcs are averaged after the inputs of all marked
arcs in the tuple and the unmarked cycles have been revealed. -/
theorem arc_read :
    (joint p).E (fun w => arcInteraction c P ρ g w e) =
    (joint p).E (fun w => ∑ v ∈ tuples P e,
      product c P ρ g w v * conditional c P ρ g w p (starts v)) := by
  have k (w) : arcInteraction c P ρ g w e = ∑ v ∈ tuples P e,
      product c P ρ g w v * other c P ρ g w (starts v) :=
    interaction_eq P (arcSize c P ρ g w) e
  simp only [k,Law.sum]
  exact sum_congr rfl fun v h => screened_total p (fun w u => hold_product c P ρ g w h u)

theorem arc_interaction {M : (G → Bool) → ℝ}
    (q : ∀ i, 0 ≤ ρ i) (m : ∀ w, 0 < (joint p).mass w → 0 ≤ M w)
    (u : ∀ w, 0 < (joint p).mass w → ∀ A ⊆ P, A.card ≤ e →
      conditional c P ρ g w p A ≤ M w) :
    (joint p).E (fun w => arcInteraction c P ρ g w e) ≤
    (joint p).E (fun w => total c P ρ g w ^ e * M w) := by
  rw [arc_read]
  apply Law.mono_on
  intro w h
  have a : arcs c P ρ g w ≤ total c P ρ g w :=
    le_add_of_nonneg_left (add_nonneg (signed_pos c P g w q) (cycles_pos c P g w q))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (arcs_pos c P g w q) a _) (m w h))
  rw [arcs,← tuple_power,sum_mul]
  exact sum_le_sum fun v k => mul_le_mul_of_nonneg_left
    (u w h _ (starts_sub P k) (starts_small v)) (prod_nonneg fun _ _ => qpos q _)

end Current.Moment

end PD3
