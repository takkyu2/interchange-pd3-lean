module

public import PD3.BatchNoise

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
  {s : ℝ} {n r : ℕ} {ω : Ω}

theorem delta_second (P : X → Prop) (i : I) :
    (batch I X).E (fun x => (sampleDelta P (x i))^2) ≤ (uniform X).prob P := by
  rw [batch,joint_eval _ i (fun z => (sampleDelta P z)^2)]
  let a := (uniform X).prob P
  have e (z : X) : (sampleDelta P z)^2 = ind (P z) - 2*a*ind (P z) + a^2 := by
    change (ind (P z) - a)^2 = _
    unfold ind
    split <;> ring
  simp only [e,Law.add,Law.sub,Law.const_mul,Law.const]
  change a - 2*a*a + a^2 ≤ a
  nlinarith

theorem delta_sum (P : X → Prop) :
    (batch I X).E (fun x => (∑ i, sampleDelta P (x i))^2) ≤ Fintype.card I * (uniform X).prob P := by
  simp only [pow_two,sum_mul]
  simp only [mul_sum]
  rw [Law.sum (batch I X) univ (fun i x => ∑ j, sampleDelta P (x i) * sampleDelta P (x j))]
  refine (sum_le_sum (g := fun _ => (uniform X).prob P) fun i _ => ?_).trans_eq (by simp)
  rw [Law.sum (batch I X) univ (fun j x => sampleDelta P (x i) * sampleDelta P (x j)),
    sum_eq_single i (fun j _ h => sampleDelta_cross P (Ne.symm h)) (by simp)]
  simpa only [pow_two] using delta_second P i

theorem frac_variance [Nonempty I] (P : X → Prop) :
    (batch I X).E (fun x => (frac P x - (uniform X).prob P)^2) ≤
      (uniform X).prob P / Fintype.card I := by
  have a : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have e (x : I → X) : frac P x - (uniform X).prob P =
      (∑ i, sampleDelta P (x i)) / Fintype.card I := by
    have y : ((hits P x).card:ℝ) = ∑ i, ind (P (x i)) := by
      rw [hits,← show ∑ _i ∈ univ.filter (fun i => P (x i)), (1:ℝ) =
        ((univ.filter (fun i => P (x i))).card:ℝ) by simp,sum_filter]
      rfl
    simp only [frac,y,sampleDelta,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  simp only [e,div_pow]
  simp only [div_eq_mul_inv,Law.mul_const]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact (delta_sum (I := I) P).trans_eq (by field_simp)

def tallyWeight (s : ℝ) (n : ℕ) (ω : Ω) (y : I → Point 3 n) (C : Finset Loc) :=
  ((tally s n ω y C).card:ℝ) / Fintype.card I

omit [DecidableEq I] in
theorem weight_frac (s : ℝ) (n : ℕ) (ω : Ω) (y : I → Point 3 n) (C : Finset Loc) :
    tallyWeight s n ω y C = frac (fun x => classAt s n ω x = C) y := by
  have a : hits (fun x => classAt s n ω x = C) y = tally s n ω y C := by
    ext i; simp only [hits,tally,mem_filter]
  rw [tallyWeight,frac,a]

def tallyError (s : ℝ) (n : ℕ) (ω : Ω) (y : I → Point 3 n) :=
  ∑ C ∈ loops s n ω, (tallyWeight s n ω y C - C.card / V n)^2

theorem tally_second [Nonempty I] (s : ℝ) (n : ℕ) (ω : Ω) :
    (batch I (Point 3 n)).E (tallyError s n ω) ≤ 1/(Fintype.card I:ℝ) := by
  unfold tallyError
  rw [Law.sum _ _ (fun C y => (tallyWeight s n ω y C - C.card / V n)^2)]
  refine (sum_le_sum (g := fun C => (C.card / V n) / (Fintype.card I:ℝ)) fun C h => ?_).trans_eq ?_
  · have a := frac_variance (I := I) (fun x => classAt s n ω x = C)
    simp only [weight_frac]
    rw [class_prob (s := s) (n := n) (ω := ω) h] at a
    exact a
  rw [← sum_div,← sum_div,← Nat.cast_sum,loops_card]
  exact congrArg (· / (Fintype.card I:ℝ)) (div_self (V_pos n).ne')


def countNoise (s : ℝ) (n : ℕ) (ω : Ω) (y : I → Point 3 n) :=
  Real.sqrt (tallyError s n ω y)

omit [DecidableEq I] in
theorem tally_deviation {C : Finset Loc} (a : C ∈ loops s n ω) (y : I → Point 3 n) :
    |tallyWeight s n ω y C - C.card / V n| ≤ countNoise s n ω y := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun C => (tallyWeight s n ω y C - C.card / V n)^2)
    (fun _ _ => sq_nonneg _) a

theorem count_mean [Nonempty I] (s : ℝ) (n : ℕ) (ω : Ω) :
    (batch I (Point 3 n)).E (countNoise s n ω) ≤ noise (Fintype.card I) := by
  apply Real.le_sqrt_of_sq_le
  refine (Probe.mean_sq _ _).trans (le_trans (Law.mono _ fun y => ?_) (tally_second s n ω))
  rw [countNoise,Real.sq_sqrt (show 0 ≤ tallyError s n ω y from
    sum_nonneg fun _ _ => sq_nonneg _)]



def samplingError (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :=
  countNoise s n ω y + (|activeCount s n r ω y - population (physical s n ω) r| +
    |drift s n r ω| + ind (defect (physical s n ω) y r))

theorem sampling_mean [Nonempty I] (s : ℝ) (n r : ℕ) (ω : Ω) :
    (batch I (Point 3 n)).E (samplingError s n r ω) ≤ budget I s n r ω := by
  have z := batch_noise (I := I) (fun x => Long (physical s n ω) x r)
  unfold samplingError budget
  rw [two_mul]
  simp only [Law.add,Law.const,add_assoc]
  exact add_le_add (count_mean s n ω) (add_le_add z le_rfl)

variable {y : I → Point 3 n}

omit [DecidableEq I] in
theorem sampling_report :
    countNoise s n ω y + (|((liveSet s n ω r y).card:ℝ) / Fintype.card I - Nm s n / V n| *
      ind (¬defect (physical s n ω) y r) + ind (defect (physical s n ω) y r)) ≤
    samplingError s n r ω y := by
  rw [samplingError,drift]
  refine add_le_add le_rfl (add_le_add ?_ le_rfl)
  by_cases a : defect (physical s n ω) y r
  · rw [ind_false (not_not.mpr a),mul_zero]
    positivity
  rw [ind_true a,mul_one,← live_frac a]
  exact abs_sub_le _ _ _



omit [DecidableEq I] in
theorem count_le_error : countNoise s n ω y ≤ samplingError s n r ω y :=
  sampling_report.trans' (le_add_of_nonneg_right
    (add_nonneg (mul_nonneg (abs_nonneg _) (ind_mem _).1) (ind_mem _).1))

omit [DecidableEq I] in
theorem sampling_nn : 0 ≤ samplingError s n r ω y :=
  le_trans (Real.sqrt_nonneg _) count_le_error

omit [DecidableEq I] in
theorem sampling_good (h : samplingError s n r ω y < 1) :
    ¬defect (physical s n ω) y r ∧
    |((liveSet s n ω r y).card:ℝ) / Fintype.card I - Nm s n / V n| ≤
      samplingError s n r ω y := by
  have b : 0 ≤ countNoise s n ω y := Real.sqrt_nonneg _
  have v := sampling_report (s := s) (r := r) (ω := ω) (y := y)
  by_cases a : defect (physical s n ω) y r
  · rw [ind_true a,ind_false (not_not.mpr a),mul_zero,zero_add] at v
    exact False.elim (h.not_ge ((le_add_of_nonneg_left b).trans v))
  rw [ind_true a,ind_false a,add_zero,mul_one] at v
  exact ⟨a,(le_add_of_nonneg_left b).trans v⟩


end Marks

end PD3
