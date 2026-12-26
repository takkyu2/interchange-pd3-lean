module

public import PD3.PowerYoung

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

variable {ρ} (q : ∀ i, 0 ≤ ρ i) (a : ∀ i, Conserved c (g i))
include q a

theorem completed :
    (joint p).E (fun w => total c P ρ g w ^ (e+1)) ≤ master e *
      ((joint p).E (fun w => diagonal c P ρ g w e) +
        (joint p).E (fun w => billMoment c P ρ g w p good e)) :=
  moment_bound c P ρ g p good e (M := fun w => ceiling c P ρ g w p e) q a
    (fun w _ => ceiling_pos c P ρ g w p e q) (fun w _ => ceiling_ge c P ρ g w p e)

theorem interaction_moment :
    (joint p).E (fun w => arcInteraction c P ρ g w e) ≤
    (joint p).E (fun w => billMoment c P ρ g w p good e) := by
  have b := interaction_bound c P g p good e q a (M := fun w => ceiling c P ρ g w p e)
    (fun w _ => ceiling_pos c P ρ g w p e q) (fun w _ => ceiling_ge c P ρ g w p e)
  refine le_trans ?_ b
  apply Law.mono
  intro w
  exact le_add_of_nonneg_left (sum_nonneg fun C h => mul_nonneg
    (pow_nonneg (sub_nonneg.mpr (cycle_le c P g w q h)) _) (qpos q _))

theorem remove_mean {l : ℝ} (h : 0 ≤ l) (U R : Finset S) (s : R ⊆ U) :
    (∑ x ∈ R, l * ((joint p).E (fun w => diagonal c (P ∪ U.erase x) ρ g w e) -
        (joint p).E (fun w => diagonal c (P ∪ U) ρ g w e))) ≤
      2 * ((joint p).E (fun w => diagonal c (P ∪ U) ρ g w e) +
        joinPrice e l * (joint p).E (fun w => billMoment c (P ∪ U) ρ g w p good e)) := by
  have v := (joint p).mono fun w => remove_all c P ρ g w e h q U R s
  simp only [Law.sum,Law.const_mul,Law.add,Law.sub] at v
  exact v.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (interaction_moment c (P ∪ U) g p good e q a)
      (joinPrice_pos e h))) (by norm_num))

end Current.Moment

end PD3
