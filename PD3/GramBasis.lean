module

public import PD3.Polarize

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real Stein Marks Blocks VectorOrder Gap Gap.Wind
variable {θ K c s : ℝ} {v w : R3} {k n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {ρ : Equiv.Perm I} {b : I → R3}


variable {d e : Fin 3} {x : I → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem gauge_turn (K : ℝ) (i d e : Fin 3) :
    xRot i (gauge (I := I) K (unitVec d) (unitVec e)) =
      gauge K (unitVec (Axis.swap i d)) (unitVec (Axis.swap i e)) := by
  funext S ρ x b
  simp only [xRot,Blocks.gauge,productAt,unit_at]
  simp only [unitVec,direction,(Axis.swap i).injective.eq_iff]

theorem turn_entries (hs : 0 < s) (i : Fin 3)
    (a : Calibrated s K R (unitVec d) (unitVec e)) :
    Calibrated s K R (unitVec (Axis.swap i d)) (unitVec (Axis.swap i e)) := by
  filter_upwards [a] with q h
  refine h.congr (fun n => ?_)
  rw [← gauge_turn,avg,avg]
  exact (xRead_iso hs i n (R n) _).integral_eq

theorem move_pair : ∀ d e : Fin 3, d ≠ e → ∃ i j k : Fin 3,
    Axis.swap k (Axis.swap j (Axis.swap i 0)) = d ∧
    Axis.swap k (Axis.swap j (Axis.swap i 1)) = e := by decide

theorem all_entries (hs : 0 < s)
    (a : Calibrated s K R (unitVec 0) (unitVec 0))
    (b : Calibrated s K R (unitVec 0) (unitVec 1)) :
    ∀ d e, Calibrated s K R (unitVec d) (unitVec e) := by
  intro d e
  by_cases h : d = e
  · subst e; simpa only [Axis.first] using turn_entries hs d a
  obtain ⟨i,j,k,rfl,rfl⟩ := move_pair d e h
  exact turn_entries hs k (turn_entries hs j (turn_entries hs i b))

theorem expand_scalar (v w : R3) :
    scalar v w = ∑ i, ∑ j, v i * w j * scalar (unitVec i) (unitVec j) := by
  simp [unitVec,direction,scalar,mul_ite]

omit [Fintype I] [DecidableEq I] in
theorem expand_product (v w : R3) (S : Finset I) (b : I → R3) :
    productAt v w S b = ∑ i, ∑ j, v i * w j * productAt (unitVec i) (unitVec j) S b := by
  have a (x : R3) : scalar v x * scalar w x =
      ∑ i, ∑ j, v i * w j * (x i * x j) := by
    unfold scalar
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp only [productAt,unit_at,a,mul_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype I] [DecidableEq I] in
theorem expand_error (K : ℝ) (v w : R3) (S : Finset I) (b : I → R3) :
    productAt v w S b - K * scalar v w = ∑ i, ∑ j, v i * w j *
      (productAt (unitVec i) (unitVec j) S b - K * scalar (unitVec i) (unitVec j)) := by
  rw [expand_product,expand_scalar,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring


def matrixSize (v w : R3) := 1 + ∑ i, ∑ j, |v i*w j|

omit [Fintype I] [DecidableEq I] in
theorem basis_cost (K : ℝ) (v w : R3) (S : Finset I) (ρ : Equiv.Perm I)
    (x : I → ℝ) (b : I → R3) :
    gauge K v w S ρ x b ≤ matrixSize v w * gaugeSum K unitVec S ρ x b := by
  have t : 0 ≤ ∑ i, ∑ j, |v i*w j| := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have y := gauge_sum_nn K unitVec S ρ x b
  rcases le_or_gt 1 (gaugeSum K unitVec S ρ x b) with h|h
  · exact (gauge_range ..).2.trans (h.trans (le_mul_of_one_le_left y (le_add_of_nonneg_right t)))
  have f (i j : Fin 3) :
      |productAt (unitVec i) (unitVec j) S b - K * scalar (unitVec i) (unitVec j)| ≤
      gaugeSum K unitVec S ρ x b := by
    have a : gauge K (unitVec i) (unitVec j) S ρ x b ≤ gaugeSum K unitVec S ρ x b :=
      (single_le_sum (f := fun j => gauge K (unitVec i) (unitVec j) S ρ x b)
        (fun _ _ => (gauge_range ..).1) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, gauge K (unitVec i) (unitVec j) S ρ x b)
        (fun _ _ => sum_nonneg fun _ _ => (gauge_range ..).1) (mem_univ i))
    exact (min_le_iff.mp a).resolve_left (not_le.mpr h)
  rw [matrixSize,add_mul,one_mul]
  refine (min_le_right ..).trans (le_add_of_nonneg_of_le y ?_)
  rw [expand_error,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (f i j) (abs_nonneg _)


end Detect

end PD3
