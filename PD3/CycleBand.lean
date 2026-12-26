module

public import PD3.ReturnTest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Wind
open Pin PD3.Dyadic
variable {s : ℝ} {n m a M i : ℕ} {ω : Ω} {C : Finset Loc}

theorem loop_step (h : C ∈ loops s n ω) (x : Loc) (hx : x ∈ C) :
    box s n ω x ∈ C := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  obtain ⟨b,j,rfl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨box_mem s n ω _ b,j+1,iterate_succ_apply' ..⟩

theorem loop_length (h : C ∈ loops s n ω) {x : Loc} (hx : x ∈ C) :
    life s n x ω = C.card := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  rw [← orbit_fiber (box_inj ..) (box_mem s n ω) z] at hx
  rw [life,(mem_filter.mp hx).2]

theorem sum_arcs (h : C ∈ loops s n ω) (m : ℕ) :
    (∑ x ∈ C, (S s n ω x m 0:ℝ)) = m * (D s n ω C 0:ℝ) := by
  simp only [S,Finset.sum_apply,Int.cast_sum]
  have y (j) := sum_reindex C ((box s n ω)^[j]) ((box_inj s n ω).iterate j)
    (fun _ hx => iterate_mem (loop_step h) hx _) (fun x => (lift s n ω x 0:ℝ))
  rw [sum_comm]
  simp only [y,sum_const,card_range,nsmul_eq_mul,D,Finset.sum_apply,Int.cast_sum]

theorem loop_cs (h : C ∈ loops s n ω) (p : 0 < m) (b : C.card ≤ 4*m) :
    (D s n ω C 0:ℝ)^2 ≤ 4 * ((∑ x ∈ C, (S s n ω x m 0:ℝ)^2) / m) := by
  have y := sum_mul_sq_le_sq_mul_sq C (fun _ => (1:ℝ)) (fun x => (S s n ω x m 0:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sum_arcs h] at y
  have a := y.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast b : (C.card:ℝ) ≤ 4*m)
    (sum_nonneg fun x _ => sq_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr p : (0:ℝ) < m)
  linarith only [a]

theorem selected_size (h : C ∈ loops s n ω) (b : 2*a+1 < C.card) :
    ∃ i ∈ range (scales n), a + 2^i < C.card ∧ C.card ≤ 4*2^i := by
  let i := Nat.log 2 (C.card/2)
  have w : C.card ≤ volumeN n := (card_le_card (loop_sub h)).trans_eq (size_eq n)
  have z : 2^i ≤ C.card/2 := Nat.pow_log_le_self 2 (by omega)
  have v : C.card/2 < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at v
  refine ⟨i,mem_range.mpr ?_,by omega,by omega⟩
  have e : 2^(i+1) ≤ volumeN n+1 := by rw [pow_succ]; omega
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr e

end Gap.Wind

end PD3
