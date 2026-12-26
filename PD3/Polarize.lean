module

public import PD3.TiltMean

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

def unitVec (d : Fin 3) : R3 := direction d 1

theorem unit_at (d : Fin 3) (x : R3) : scalar (unitVec d) x = x d := by
  rw [unitVec,scalar_dir,one_mul]

theorem scalar_plus (v w y : R3) : scalar (v+w) y = scalar v y + scalar w y := by
  simp only [scalar,Pi.add_apply,add_mul,sum_add_distrib]

theorem scalar_swap (v w : R3) : scalar v w = scalar w v := sum_congr rfl fun _ _ => mul_comm ..

omit [Fintype I] [DecidableEq I] in
theorem cross (v w : R3) (S : Finset I) (b : I → R3) :
    productAt (v+w) (v+w) S b =
      productAt v v S b + productAt w w S b + 2 * productAt v w S b := by
  unfold productAt
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun l _ => by rw [scalar_plus]; ring

theorem cross_scalar (v w : R3) :
    scalar (v+w) (v+w) = scalar v v + scalar w w + 2 * scalar v w := by
  rw [scalar_plus,scalar_swap v (v+w),scalar_swap w (v+w),scalar_plus,scalar_plus,scalar_swap w v]
  ring

theorem trunc_cross {a b c d : ℝ} (h : c = a + b + 2*d) :
    min 1 |d| ≤ min 1 |a| + min 1 |b| + min 1 |c| := by
  have u (x : ℝ) : 0 ≤ min 1 |x| := le_min zero_le_one (abs_nonneg _)
  rcases le_total 1 |a| with v|v
  · rw [min_eq_left v]
    exact (min_le_left ..).trans ((le_add_of_nonneg_right (u b)).trans (le_add_of_nonneg_right (u c)))
  rcases le_total 1 |b| with w|w
  · rw [min_eq_left w]
    exact (min_le_left ..).trans ((le_add_of_nonneg_left (u a)).trans (le_add_of_nonneg_right (u c)))
  rcases le_total 1 |c| with y|y
  · rw [min_eq_left y]
    exact (min_le_left ..).trans (le_add_of_nonneg_left (add_nonneg (u a) (u b)))
  rw [min_eq_right v,min_eq_right w,min_eq_right y]
  refine (min_le_right ..).trans (abs_le.mpr ?_)
  constructor <;> linarith only [h,abs_nonneg a,abs_nonneg b,abs_nonneg c,le_abs_self a,
    le_abs_self b,le_abs_self c,neg_le_abs a,neg_le_abs b,neg_le_abs c]

omit [Fintype I] [DecidableEq I] in
theorem cross_cost (K : ℝ) (v w : R3) (S : Finset I) (ρ : Equiv.Perm I)
    (x : I → ℝ) (b : I → R3) :
    gauge K v w S ρ x b ≤ gauge K v v S ρ x b + gauge K w w S ρ x b +
      gauge K (v+w) (v+w) S ρ x b := by
  apply trunc_cross
  rw [cross,cross_scalar]
  ring

theorem cross_mean (s K : ℝ) (n r : ℕ) (v w : R3) :
    avg s n r (gauge (I := I) K v w) ≤ avg s n r (gauge (I := I) K v v) +
      avg s n r (gauge (I := I) K w w) + avg s n r (gauge (I := I) K (v+w) (v+w)) := by
  have i (u : R3) := xRead_int (gauge_small (I := I) K u u) s n r
  have j : Integrable (fun ω => xRead s n r (gauge (I := I) K v v) ω +
      xRead s n r (gauge (I := I) K w w) ω) (law 3 s) := (i v).add (i w)
  unfold avg
  rw [← integral_add (i v) (i w),← integral_add j (i (v+w))]
  refine integral_mono (xRead_int (gauge_small K v w) s n r) (j.add (i (v+w))) ?_
  intro ω
  simp only [xRead,← Law.add]
  exact Law.mono _ fun _ => cross_cost ..

theorem calibrated_cross (a : Calibrated s K R v v) (b : Calibrated s K R w w)
    (c : Calibrated s K R (v+w) (v+w)) : Calibrated s K R v w := by
  filter_upwards [a,b,c] with q y z t
  have f := (y.add z).add t
  simp only [zero_add] at f
  exact squeeze_zero (fun _ => integral_nonneg fun _ => (gauge_read_unit ..).1)
    (fun n => cross_mean s K n (R n) v w) f

end Detect

end PD3
