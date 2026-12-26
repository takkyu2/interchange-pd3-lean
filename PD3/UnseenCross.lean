module

public import PD3.QuietLine

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s d C A η Q : ℝ} {n r m k M : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] {y : I → Point 3 n} {ω : Ω}

omit [DecidableEq I] in
theorem unseen_energy (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :
    Phi s n ω - snapped s n ω r y (fun _ => 1) =
      ∑ B ∈ (loops s n ω).filter (fun B => ¬touched s n r ω y B), energy s n ω B := by
  have a : snapped s n ω r y (fun _ => 1) =
      ∑ B ∈ (loops s n ω).filter (touched s n r ω y), energy s n ω B := by
    rw [sum_filter,snapped]
    simp only [one_mul]
    refine sum_congr rfl fun B _ => ?_
    split
    next h => exact (ite_eq_left (show touched s n r ω y B from h)).symm
    next h => exact (ite_eq_right (show ¬ touched s n r ω y B from h)).symm
  rw [a,sub_eq_iff_eq_add',sum_filter_add_sum_filter_not]
  rfl

omit [DecidableEq I] in
theorem unseen_cross (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :
    omitted s n r ω y ^ 2 ≤ windCount s n ω *
      (Phi s n ω - snapped s n ω r y (fun _ => 1)) := by
  let Y := (loops s n ω).filter (fun B => ¬touched s n r ω y B)
  let f := fun B => ind (D s n ω B 0 ≠ 0)
  have e (B) : f B * cycleEnd s n ω B = cycleEnd s n ω B := by
    by_cases h : D s n ω B 0 = 0 <;> simp [f,h,cycleEnd]
  have i (B) : f B ^ 2 = f B := by
    by_cases h : D s n ω B 0 = 0 <;> simp [f,h]
  have a := sum_mul_sq_le_sq_mul_sq Y f (cycleEnd s n ω)
  simp only [e,i,cycleEnd_sq] at a
  rw [unseen_energy]
  exact a.trans (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => (ind_mem _).1)
    (sum_nonneg fun _ _ => energy_nonneg ..))

/-- A deterministic split. A can grow by any polylogarithmic factor,
independently of the number of sampled marks. -/
theorem small_part {x H N E : ℝ} (p : 0 < A) (n : 0 ≤ N) (b : 0 ≤ E)
    (e : x^2 ≤ N*E) :
    (1+H) * min 1 |x| ≤ (3*(1+H^2)+N)/A + A^3*E := by
  let y := min 1 |x|
  have a : 0 ≤ y := le_min zero_le_one (abs_nonneg _)
  have u : y^2 ≤ y := by rw [pow_two]; exact mul_le_of_le_one_right a (min_le_left ..)
  have g : (1+H)*y*A ≤ (1+H)^2 + A^2*y := by
    nlinarith only [sq_nonneg (1+H-A*y),mul_le_mul_of_nonneg_left u (sq_nonneg A),
      mul_nonneg (sq_nonneg A) a,sq_nonneg (1+H)]
  have h : A^2*|x| ≤ N + A^4*E := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs,← pow_mul,show 2*2 = 4 by decide]
    nlinarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ A^4),
      sq_nonneg (N-A^4*E),mul_nonneg n (mul_nonneg (by positivity : 0 ≤ A^4) b)]
  rw [← sub_le_iff_le_add,le_div_iff₀ p]
  change ((1+H)*y-_) * A ≤ _
  have t : A^2*y ≤ N + A^4*E :=
    (mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg A)).trans h
  linarith only [g,t,sq_nonneg (H-1),sq_nonneg H]

end Marks

end PD3
