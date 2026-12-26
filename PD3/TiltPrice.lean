module

public import PD3.DampingLoss

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


namespace Detect
open Real Stein Marks Blocks VectorOrder Gap Gap.Wind
variable {θ K c s : ℝ} {v w : R3} {k n r m : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {ρ : Equiv.Perm I} {b : I → R3}


open Separation
variable {η : ℝ} {y : I → Point 3 n}


def topWeight (s : ℝ) (n : ℕ) (ω : Ω) := spread (theta 3 s) (share s n ω 0)

def tilt (s K : ℝ) (n r : ℕ) (v : R3) (ω : Ω) (y : I → Point 3 n) :=
  topWeight s n ω * view s n r (gauge K v v) ω y

def weighted (I : Type) [Fintype I] [DecidableEq I] (s K : ℝ) (n r : ℕ) (v : R3) (ω : Ω) :=
  topWeight s n ω * xRead s n r (gauge (I := I) K v v) ω

theorem weight_meas (s : ℝ) (n : ℕ) : Measurable (topWeight s n) := by
  have q := share_meas s n 0
  unfold topWeight spread proportion
  fun_prop

theorem gauge_read_unit (s K : ℝ) (n r : ℕ) (v w : R3) (ω : Ω) :
    xRead s n r (gauge (I := I) K v w) ω ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Law.nonneg_E _ fun _ => (gauge_range ..).1,
    (le_abs_self _).trans (xRead_bound (gauge_small K v w) s n r ω)⟩

theorem weighted_int (s K : ℝ) (n r : ℕ) (v : R3) :
    Integrable (weighted I s K n r v) (law 3 s) := by
  have a : Measurable (weighted I s K n r v) :=
    (weight_meas s n).mul (xRead_meas s n r (gauge K v v))
  refine (integrable_const (1:ℝ)).mono' a.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [norm_eq_abs,weighted,abs_mul,abs_of_nonneg (show 0 ≤ topWeight s n ω from (spread_bounds ..).1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (spread_bounds ..).2).trans
    (xRead_bound (gauge_small K v v) s n r ω)

theorem tilt_price [Nonempty I] (p : resolved s n r 1 η ω y)
    (t : 0 < theta 3 s) (h : 0 ≤ K) (v : R3) :
    |tilt s K n r v ω y| ≤ sensitivity (theta 3 s) (strength K v) * samplingError s n r ω y +
      (sensitivity (theta 3 s) (strength K v) * |theta 3 s - Nm s n / V n| +
        detectCost (strength K v) * view s n r (diffTest (theta 3 s) (strength K v) v) ω y) := by
  let S := liveSet s n ω r y
  let ρ := Marks.order (physical s n ω) y
  let u := samplingError s n r ω y + |theta 3 s - Nm s n / V n|
  have l : samplingError s n r ω y ≤ u := le_add_of_nonneg_right (abs_nonneg _)
  have j : |theta 3 s - S.card / (Fintype.card I:ℝ)| ≤ u := by
    have k := (sampling_good (p.2.2.trans_le (min_le_left ..))).2
    rw [abs_sub_comm]
    exact (abs_sub_le _ (Nm s n / V n) _).trans (add_le_add k (abs_sub_comm ..).le)
  have z : |topWeight s n ω - stage S ρ| ≤ 3/(theta 3 s)*u := by
    refine (spread_pair (proportion_bounds ..) (props_unit S ρ)).trans ?_
    rw [← profile_one t (share_nonneg ..),props_eq]
    have f (i : Fin 1) : |share s n ω 0 - fractions S ρ 1 i| ≤ u := by
      rw [abs_sub_comm,Subsingleton.elim i (0 : Fin 1)]
      exact (p.fractions_close 0).trans l
    convert profile_close (p := fun _ : Fin 1 => share s n ω 0) t le_rfl
      (sampling_nn.trans l) (fraction_nn S ρ 1) j f 0 using 1
    norm_num
  have a : |topWeight s n ω - spread (theta 3 s) (largest S ρ)| ≤ 1/(theta 3 s)*u := by
    refine (spread_lip t _ _).trans ?_
    rw [abs_sub_comm,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right ((p.fractions_close 0).trans l) t.le
  have nn : 0 ≤ tilt s K n r v ω y := mul_nonneg (spread_bounds ..).1 (gauge_range ..).1
  rw [abs_of_nonneg nn,← add_assoc,← mul_add]
  exact detect_control (z := productAt v v S (xVector s n ω y)) (strength_nn h v)
    (sum_nonneg fun i _ => mul_self_nonneg _) (stage_unit S ρ) z a

end Detect

end PD3
