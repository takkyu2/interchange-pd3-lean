module

public import PD3.PowerClosure

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology
namespace PD3

open Toth34 Toth34.Readers Toth34.Route
namespace Current.Moment
variable {S : Type} [DecidableEq S] {B U R : Finset S} {F : Finset S → ℝ}
  {K l : ℝ}

/-- Closed finite recursion. The same extra set is used across the
clock experiment. The fixed pins may be random and may meet it. -/
theorem maximum (B : Finset S) (T F G : Finset S → ℝ) (e : ℕ)
    (p : 0 ≤ K)
    (t : ∀ U ⊆ B, 0 ≤ T U) (f : ∀ U ⊆ B, F U ≤ T U)
    (g : ∀ U ⊆ B, tolerance e B.card * G U ≤ K + 2*T U)
    (k : ∀ U ⊆ B, T U ≤ master e * (F U + G U))
    (m : ∀ U ⊆ B, ∀ A ⊆ U,
      (∑ x ∈ A, scale e B.card * (F (U.erase x) - F U)) ≤
        2 * (F U + joinPrice e (scale e B.card) * G U))
    (u : R ⊆ B) : T R ≤ 2*master e * F B + K := by
  obtain ⟨V,v,h⟩ := exists_max_image B.powerset T
    ⟨B,mem_powerset.mpr subset_rfl⟩
  have j := mem_powerset.mp v
  have z := t V j
  let Q := (K + 2*T V)/tolerance e B.card
  have d := zero_lt_one.trans_le (tolerance_one e B.card)
  have a : 0 ≤ Q := by unfold Q; positivity
  have r (U) (i : U ⊆ B) : G U ≤ Q :=
    (le_div_iff₀' d).mpr ((g U i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h U (mem_powerset.mpr i)) (by norm_num))))
  have l := joinPrice_pos e (scale_pos e B.card).le
  have c := zero_le_one.trans (master_one e)
  refine (h R (mem_powerset.mpr u)).trans
    (close_scalar z a l (depth_pos B.card) p rfl rfl
      ((k V j).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (r V j)) c))
      (mul_div_cancel₀ _ d.ne').le ?_)
  apply all_pins (B := B) (R := V) (F := F) (by positivity) _ j
  intro U i A b
  exact (m U i A b).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((f U i).trans (h U (mem_powerset.mpr i)))
      (mul_le_mul_of_nonneg_left (r U i) l)) (by norm_num))

end Current.Moment

end PD3
