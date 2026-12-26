module

public import PD3.WeightedLimit

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace MeshLift
open Slots
set_option synthInstance.maxSize 512
variable {s : ℝ} {n : ℕ}

open Current Current.PeriodFlow

open Grid

theorem dir_count (n : ℕ) (s : ℝ) (m : ℕ) (d : Fin 3) :
    (∑ i : Indices 3 n s m, direction d i ^ 2) = V n * slots s m := by
  have e : (∑ a : ↥(bonds 3 n), ind (a.val.2 = d) ^ 2) = V n := by
    rw [sum_coe_sort (bonds 3 n) (fun e => ind (e.2 = d)^2),bonds,sum_product]
    simp [ind,ite_pow,size_eq,V]
  rw [show (∑ i : Indices 3 n s m, direction d i ^ 2) =
    ∑ _i : ↥(range (pieces s)), ∑ e : ↥(bonds 3 n), ∑ _j : Fin (m+1),
      ind (e.val.2 = d) ^ 2 by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type,direction]]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,e]
  simp [slots]
  ring

theorem rate_guard (hs : 0 < s) (n m : ℕ) (i : Indices 3 n s m) (b : Bool) :
    0 < (gates n s m i).mass b := by
  have t := (gates n s m i).bool_norm
  have k : (gates n s m i).mass true = chance s m := equal_rate hs _ _ _
  rw [k,chance] at t
  rw [chance] at k
  have a : 0 < stepSize s m := div_pos hs (Nat.cast_pos.mpr (slots_pos s m))
  have d := Real.exp_lt_one_iff.mpr (neg_neg_of_pos a)
  have r := Real.exp_pos (-stepSize s m)
  cases b <;> linarith

theorem grounded_table (hs : 0 < s) {P : Finset (Point 3 n)} (t : P.Nonempty) (m : ℕ) :
    Grounded (table n s m).circuit.wiring (gates n s m) (pins (table n s m) P) := by
  refine chart_grounded (table n s m) (chart 3 n (by decide)) ?_
    (gates n s m) (rate_guard hs n m) t
  intro e he
  change e ∈ net 3 n at he
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  exact ⟨(⟨0,by simp [pieces]⟩,a,0),rfl⟩

theorem rate_sum (hs : 0 < s) (n m : ℕ) (d : Fin 3) :
    (∑ i : Indices 3 n s m,
      2 * ((gates n s m i).mass true / (gates n s m i).mass false) * (direction d i)^2) ≤
        2 * s * V n / Real.exp (-stepSize s m) := by
  have f (i : Indices 3 n s m) : (gates n s m i).mass false = Real.exp (-stepSize s m) := by
    have b := (gates n s m i).bool_norm
    rw [gates,equal_rate hs,chance] at b
    rw [gates]; linarith
  have a : 0 < (slots s m:ℝ) := Nat.cast_pos.mpr (slots_pos s m)
  have y : chance s m ≤ stepSize s m := by
    rw [chance]; linarith [Real.add_one_le_exp (-stepSize s m)]
  have q (i : Indices 3 n s m) : (gates n s m i).mass true = chance s m := equal_rate hs _ _ _
  simp only [q,f,← mul_sum,dir_count]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right y (Real.exp_pos _).le) (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (V_pos n).le a.le))
  exact le_of_eq (by unfold stepSize; field_simp)

end MeshLift


end PD3
