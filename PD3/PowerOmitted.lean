module

public import PD3.PowerWeighted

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

def cutSum := ∑ C ∈ internal (c.perm w) P,
  (1-selected c p P good (dead (c.perm w) P \ C) w) * cycleSize c ρ g w C

variable {ρ} (q : ∀ i, 0 ≤ ρ i)
include q

theorem cutSum_le : cutSum c P ρ g w p good ≤ omitted c P ρ g w p good := by
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (lost_price c p P good (g i) w) (q i))
  simp only [cutPrice,cutSum,cycleSize,quad,mul_sum,flow]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun C _ => by ring

theorem cut_interaction :
    cycleInteraction c P ρ g w e ≤ keptInteraction c P ρ g w p good e +
      total c P ρ g w ^ e * omitted c P ρ g w p good := by
  have m := total_pos c P g w q
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (cutSum_le c P g w p good q) (pow_nonneg m e)))
  rw [cycleInteraction,keptInteraction,cutSum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun C h => ?_
  rw [massTest,reading_except c P ρ g w h,selected]
  by_cases d : Accept c p P good (dead (c.perm w) P \ C) w
  · rw [ind_true d,one_mul,sub_self,zero_mul,mul_zero,add_zero]
  rw [ind_false d,zero_mul,zero_mul,zero_add,sub_zero,one_mul]
  have t : 0 ≤ cycleSize c ρ g w C := qpos q _
  have k := cycle_le c P g w q h
  apply mul_le_mul_of_nonneg_right _ t
  apply pow_le_pow_left₀ (sub_nonneg.mpr k)
  unfold total
  linarith only [t,signed_pos c P g w q,arcs_pos c P g w q]

omit [Fintype G] in
theorem cycles_vs_total : cycles c P ρ g w ≤ total c P ρ g w :=
  (le_add_of_nonneg_left (signed_pos c P g w q)).trans (le_add_of_nonneg_right (arcs_pos c P g w q))

theorem cycle_interaction (a : ∀ i, Conserved c (g i)) :
    (joint p).E (fun w => cycleInteraction c P ρ g w e) ≤
      (joint p).E (fun w => total c P ρ g w ^ e *
        (refSize c P ρ g w p good + omitted c P ρ g w p good)) := by
  refine ((joint p).mono fun w => cut_interaction c P g w p good e q).trans ?_
  simp only [mul_add,Law.add]
  refine add_le_add ?_ le_rfl
  have k := kept_interaction c P ρ g p good e q a
  have z : 0 ≤ (joint p).E (fun w => keptInteraction c P ρ g w p good e) :=
    (joint p).nonneg_E fun w => sum_nonneg fun C _ => mul_nonneg
      (massTest_pos c P ρ g w p good e q _) (qpos q _)
  refine (le_trans (by linarith only [z]) k).trans ?_
  exact (joint p).mono fun w => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (cycles_pos c P g w q) (cycles_vs_total c P g w q) _)
    (refSize_pos c P ρ g w p good q)

end Current.Moment

end PD3
