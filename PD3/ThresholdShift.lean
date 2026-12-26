module

public import PD3.ThresholdError

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind
variable {k j q n : ℕ} {t u v d a b η H L x y : ℝ} {P : ℝ → Prop}

def InitialTest (P : ℝ → Prop) (t : ℝ) :=
  (∀ x, x < t → P x) ∧ ∀ x, P x → x ≤ t

def polarity (d : ℝ) := d = 1 ∨ d = -1

theorem polarity.unit (h : polarity d) : |d| = 1 := by rcases h with rfl|rfl <;> simp

theorem threshold_shift {D : ℝ} (b : 0 < D) (e : polarity d) :
    |t-(t+d*(1/D))| = 1/D := by
  rw [sub_add_cancel_left,abs_neg,abs_mul,e.unit,one_mul,abs_of_pos (by positivity)]

theorem threshold_ind {D : ℝ} (b : 0 < D) (e : polarity d) (q : InitialTest P t)
    (v : 0 ≤ t+d*(1/D))
    (p : 0 < k) (j : ℕ) :
    d*(ind (P x) - ind (j ≤ gridCut (t+d*(1/D)) k)) ≤
      D*|x-j/(k:ℝ)| := by
  have a : 0 < (k:ℝ) := by positivity
  have i : 0 ≤ D*|x-j/(k:ℝ)| := by positivity
  rcases le_or_gt 1 (D*|x-j/(k:ℝ)|) with h|h
  · refine le_trans ?_ h
    apply (le_abs_self _).trans
    rw [abs_mul,e.unit,one_mul,abs_le]
    have z := ind_mem (P x)
    have u := ind_mem (j ≤ gridCut (t+d*(1/D)) k)
    constructor <;> linarith [z.1,z.2,u.1,u.2]
  have g := abs_lt.mp ((lt_div_iff₀' b).mpr h)
  refine le_trans ?_ i
  rcases e with rfl|rfl
  · rw [one_mul,one_mul,sub_nonpos]
    by_cases z : P x
    · have m : j ≤ gridCut (t+1/D) k :=
        Nat.le_floor ((div_le_iff₀ a).mp (by linarith only [q.2 _ z,g.1]))
      rw [ind_true z,ind_true m]
    rw [ind_false z]
    exact (ind_mem _).1
  rw [neg_one_mul,neg_one_mul,neg_nonpos,sub_nonneg]
  by_cases z : j ≤ gridCut (t+ -(1/D)) k
  · rw [neg_one_mul] at v
    have y := (div_le_iff₀ a).mpr
      ((Nat.le_floor_iff (mul_nonneg v a.le)).mp z)
    have u := q.1 x (by linarith only [y,g.2])
    rw [ind_true z,ind_true u]
  rw [ind_false z]
  exact (ind_mem _).1

theorem raw_shift {D : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) (b : 0 < D) (e : polarity d)
    (q : InitialTest P t) (v : t+d*(1/D) ∈ Set.Icc (0:ℝ) 1) (p : 0 < k) (z : j ≤ k)
    (x : ℝ) :
    let a := t+d*(1/D)
    let y := (j:ℝ)/k
    d*(ind (P x)-massTerm t-firstTerm t*x) -
      (d*(ind (j ≤ gridCut a k)-massTerm (snappedCut a k)-firstTerm (snappedCut a k)*y)
        - 8/k) ≤ 10*(1/D)+(D+40)*(|x-y|+1/((k:ℝ)+1)) := by
  intro a y
  have g : 0 < (k:ℝ) := by positivity
  have m : y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by positivity) g.le,(div_le_one g).mpr (Nat.cast_le.mpr z)⟩
  have l : |t-snappedCut a k| ≤ 1/D + 1/k :=
    (abs_sub_le t a _).trans (add_le_add (threshold_shift b e).le (snappedCut_error v p))
  have u := linear_diff (x := x) h (snappedCut_range v p) m
  let F := massTerm (snappedCut a k) + firstTerm (snappedCut a k)*y -
    (massTerm t + firstTerm t*x)
  have r : d*F ≤ 10*|t-snappedCut a k| + 6*|x-y| :=
    (le_abs_self _).trans (by rw [abs_mul,e.unit,one_mul]; exact u)
  have c : 1/(k:ℝ) ≤ 2*(1/((k:ℝ)+1)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ g (by positivity)]
    linarith only [show 1 ≤ (k:ℝ) by exact_mod_cast p]
  have i := threshold_ind (x := x) b e q v.1 p j
  change d*(ind (P x) - ind (j ≤ gridCut a k)) ≤ D*|x-y| at i
  unfold F at r
  rw [show 8/(k:ℝ) = 8*(1/k) by ring]
  linarith only [r,i,c,l,abs_nonneg (x-y),show 0 ≤ 1/((k:ℝ)+1) by positivity,
    show 0 ≤ D*(1/((k:ℝ)+1)) by positivity]

theorem threshold_upper {D : ℝ} (c : 0 < η) (h : t ∈ Set.Icc (0:ℝ) 1) (b : 0 < D)
    (e : polarity d) (q : InitialTest P t) (v : t+d*(1/D) ∈ Set.Icc (0:ℝ) 1) :
    GridUpper (thresholdPay η d t P) (stepWeight (envelope η) d (t+d*(1/D))) η
      (D+40) (10*(1/D)) := by
  refine ⟨fun _ g => threshold_bd c h e.unit.le g,step_bd c v e.unit.le,?_⟩
  intro k j a z x w
  rcases lt_or_ge k 2 with m|m
  · have l : k = 1 := by omega
    subst k
    refine ((le_abs_self _).trans (threshold_bd c h e.unit.le w)).trans ?_
    rw [stepWeight,ite_eq_right (by omega),Nat.cast_one]
    linarith only [show 0 ≤ (D+40)*|x-j/(1:ℝ)| by positivity,b,show 0 < 1/D by positivity]
  rw [thresholdPay,stepWeight,ite_eq_left ⟨m,z⟩,add_assoc,← sub_le_iff_le_add',
    ← sub_div]
  have e' := raw_shift h b e q v (a.trans_le z) z x
  have y : 1 ≤ envelope η := by linarith only [envelope_ge c]
  exact (div_le_iff₀ (by linarith : 0 < envelope η)).mpr
    (e'.trans (le_mul_of_one_le_right (by positivity) y))

end Marks

end PD3
