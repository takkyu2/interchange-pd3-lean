module

public import PD3.RosterMass

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
  {s : ℝ} {n r : ℕ} {ω : Ω}

def hits (P : X → Prop) (x : I → X) := univ.filter (fun i => P (x i))

def frac (P : X → Prop) (x : I → X) :=
  ((hits P x).card:ℝ) / Fintype.card I

def sampleDelta (P : X → Prop) (x : X) := ind (P x) - (uniform X).prob P

theorem sampleDelta_mean (P : X → Prop) :
    (uniform X).E (sampleDelta P) = 0 := by
  unfold sampleDelta
  rw [Law.sub,Law.const,Law.prob,sub_self]

theorem sampleDelta_cross (P : X → Prop) {i j : I} (h : i ≠ j) :
    (batch I X).E (fun x => sampleDelta P (x i) * sampleDelta P (x j)) = 0 := by
  rw [draw_two h (fun x y => sampleDelta P x * sampleDelta P y)]
  simp only [Two.avg,Law.const_mul,sampleDelta_mean,mul_zero,Law.const]

theorem sampleDelta_square (P : X → Prop) (i : I) :
    (batch I X).E (fun x => (sampleDelta P (x i))^2) ≤ 1 := by
  refine (Law.mono _ fun x => ?_).trans_eq (Law.const ..)
  obtain ⟨a,b⟩ := (uniform X).prob_mem P
  unfold sampleDelta ind
  split <;> nlinarith

theorem sampleDelta_sum (P : X → Prop) :
    (batch I X).E (fun x => (∑ i, sampleDelta P (x i))^2) ≤ Fintype.card I := by
  simp only [pow_two,sum_mul]
  simp only [mul_sum]
  rw [Law.sum (batch I X) univ (fun i x => ∑ j, sampleDelta P (x i) * sampleDelta P (x j))]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans_eq (by simp)
  rw [Law.sum (batch I X) univ (fun j x => sampleDelta P (x i) * sampleDelta P (x j)),
    sum_eq_single i (fun j _ h => sampleDelta_cross P (Ne.symm h)) (by simp)]
  simpa only [pow_two] using sampleDelta_square P i

def noise (m : ℕ) := Real.sqrt (1/(m:ℝ))

theorem batch_noise [Nonempty I] (P : X → Prop) :
    (batch I X).E (fun x => |frac P x - (uniform X).prob P|) ≤ noise (Fintype.card I) := by
  have a : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have e (x : I → X) : frac P x - (uniform X).prob P =
      (∑ i, sampleDelta P (x i)) / Fintype.card I := by
    have y : ((hits P x).card:ℝ) = ∑ i, ind (P (x i)) := by
      rw [hits,← show ∑ _i ∈ univ.filter (fun i => P (x i)), (1:ℝ) =
        ((univ.filter (fun i => P (x i))).card:ℝ) by simp,sum_filter]
      rfl
    simp only [frac,y,sampleDelta,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  apply Real.le_sqrt_of_sq_le
  refine (Probe.mean_sq _ _).trans ?_
  simp only [sq_abs,e,div_pow]
  simp only [div_eq_mul_inv,Law.mul_const]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact (sampleDelta_sum (I := I) P).trans_eq (by field_simp)

def activeCount (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :=
  frac (fun x => Long (physical s n ω) x r) y

omit [DecidableEq I] in
theorem live_frac {y : I → Point 3 n} (d : ¬defect (physical s n ω) y r) :
    activeCount s n r ω y = (liveSet s n ω r y).card / (Fintype.card I:ℝ) := by
  have e : hits (fun x => Long (physical s n ω) x r) y = liveSet s n ω r y := by
    ext i
    rw [liveSet,roster_iff d,hits,mem_filter,and_iff_right (mem_univ _),long_physical,
      long_iff (box_inj ..) (box_mem s n ω) (y i).property]
    rfl
  rw [activeCount,frac,e]

def slip (s : ℝ) (n r : ℕ) (ω : Ω) (C : Finset Loc) (y : I → Point 3 n) :=
  |frac (fun x => classAt s n ω x = C) y - C.card / V n| +
  |activeCount s n r ω y - population (physical s n ω) r| +
  |drift s n r ω| + ind (defect (physical s n ω) y r)

def budget (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :=
  2*noise (Fintype.card I) + |drift s n r ω| + failure I s n r ω

theorem slip_mean [Nonempty I] {C : Finset Loc} (h : C ∈ loops s n ω) :
    (batch I (Point 3 n)).E (slip s n r ω C) ≤ budget I s n r ω := by
  have y := batch_noise (I := I) (fun x => classAt s n ω x = C)
  rw [class_prob h] at y
  have z := batch_noise (I := I) (fun x => Long (physical s n ω) x r)
  unfold budget
  rw [two_mul]
  unfold slip
  simp only [Law.add,Law.const]
  exact add_le_add (add_le_add (add_le_add y z) le_rfl) le_rfl

variable {C : Finset Loc} {y : I → Point 3 n}

omit [DecidableEq I] in
theorem slip_floor : ind (defect (physical s n ω) y r) ≤ slip s n r ω C y := by
  unfold slip
  exact le_add_of_nonneg_left (by positivity)

omit [DecidableEq I] in
theorem slip_nn : 0 ≤ slip s n r ω C y := (ind_mem _).1.trans slip_floor

omit [DecidableEq I] in
theorem slip_report (d : ¬defect (physical s n ω) y r) :
    |((tally s n ω y C).card:ℝ) / Fintype.card I - C.card / V n| +
    |((liveSet s n ω r y).card:ℝ) / Fintype.card I - Nm s n / V n| ≤ slip s n r ω C y := by
  have e : hits (fun x => classAt s n ω x = C) y = tally s n ω y C := by
    ext i
    simp only [hits,tally,mem_filter]
  rw [slip,ind_false d,add_zero,add_assoc,live_frac d,drift,frac,e]
  exact add_le_add le_rfl (abs_sub_le _ _ _)

end Marks

end PD3
