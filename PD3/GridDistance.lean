module

public import PD3.SampleScale

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse
variable {s η L b Q : ℝ} {n r m k j M : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {y : I → Point 3 n} {C : Finset Loc}
  {f : ℝ → ℝ} {w : ℕ → ℕ → ℝ}

theorem grid_distance {N p m k j : ℝ} (v : 0 < N) (u : 0 < m)
    (t : 0 < k) (a : 0 ≤ j) (d : j ≤ k) :
    N * (|p-j/k| + 1/(k+1)) ≤
      2 * (|j/m - p*N| + |k/m-N| + 1/m) := by
  have z : N * |p-j/k| ≤ |j/m-p*N| + |k/m-N| := by
    rw [← abs_of_pos v,← abs_mul,abs_of_pos v,
      show N * (p-j/k) = (j/k)*(k/m-N) - (j/m-p*N) by field_simp;ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_nonneg (div_nonneg a t.le),add_comm]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one t).mpr d))
  have y : N * (1/(k+1)) ≤ |k/m-N| + 1/m := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have x : 1 / m * (k+1) = k/m+1/m := by field_simp
    rw [add_mul,x]
    linarith only [neg_le_abs (k/m-N),mul_nonneg (abs_nonneg (k/m-N)) t.le,
      one_div_nonneg.mpr u.le]
  linarith only [z,y,abs_nonneg (j/m-p*N),one_div_nonneg.mpr u.le]

def chargeRate (Q L η : ℝ) := 2 + Q + L / η * 2

def GridUpper (f : ℝ → ℝ) (w : ℕ → ℕ → ℝ) (η L b : ℝ) :=
  (∀ p ∈ Set.Icc (0:ℝ) (1/η), |f p| ≤ 1) ∧ (∀ k j, |w k j| ≤ 1) ∧
    ∀ k j : ℕ, 0 < j → j ≤ k → ∀ p ∈ Set.Icc (0:ℝ) (1/η),
      f p ≤ w k j + b + L*(|p-j/(k:ℝ)| + 1/((k:ℝ)+1))

theorem size_mem (h : C ∈ loops s n ω) (v : 0 < η) (o : η ≤ Nm s n / V n) :
    (C.card:ℝ)/Nm s n ∈ Set.Icc (0:ℝ) (1/η) := by
  have a := Nm_pos s n
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ a v,one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (card_bound h) v.le).trans ((le_div_iff₀ (V_pos n)).mp o)

def stamp (s : ℝ) (n r : ℕ) (ω : Ω) (w : ℕ → ℕ → ℝ)
    (C : Finset Loc) (y : I → Point 3 n) :=
  if r < C.card ∧ (tally s n ω y C).Nonempty then
    w (liveSet s n ω r y).card (tally s n ω y C).card else 0

omit [DecidableEq I] in
theorem stamp_bound (w' : ∀ k j, |w k j| ≤ 1) :
    |stamp s n r ω w C y| ≤ 1 := by
  unfold stamp
  split
  · exact w' ..
  simp

omit [DecidableEq I] in
theorem ratio_good (d : ¬defect (physical s n ω) y r) [Nonempty I]
    (a : r < C.card) (z : (tally s n ω y C).Nonempty)
    (v : 0 < η) (o : η ≤ Nm s n / V n) :
    let j := ((tally s n ω y C).card:ℝ)
    let k := ((liveSet s n ω r y).card:ℝ)
    η * (|(C.card:ℝ)/Nm s n-j/k| + 1/(k+1)) ≤
      2 * (slip s n r ω C y + noise (Fintype.card I)) := by
  intro j k
  have t : 0 < j := Nat.cast_pos.mpr (card_pos.mpr z)
  have p : j ≤ k := Nat.cast_le.mpr (card_le_card (tally_sub d a))
  have g : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have e := grid_distance (p := (C.card:ℝ) / Nm s n) (v.trans_le o)
    g (t.trans_le p) t.le p
  rw [← mul_div_assoc,div_mul_cancel₀ _ (Nm_pos s n).ne'] at e
  exact (mul_le_mul_of_nonneg_right o (by have := t.trans_le p; positivity)).trans
    (e.trans (mul_le_mul_of_nonneg_left
      (add_le_add (slip_report d) (noise_ge _)) (by norm_num)))

omit [DecidableEq I] in
theorem stamp_control [Nonempty I] (h : C ∈ loops s n ω) (v : 0 < η)
    (o : η ≤ Nm s n / V n) (l : 0 ≤ L) (q : 0 < Q)
    (u : r ≤ M) (z : V n / Q < M + 1)
    (b' : 0 ≤ b) (t : GridUpper f w η L b) :
    f ((C.card:ℝ)/Nm s n) ≤ stamp s n r ω w C y + b + ind (C.card ≤ M) +
      chargeRate Q L η * (slip s n r ω C y + noise (Fintype.card I)) := by
  have g := size_mem h v o
  have a := (le_abs_self _).trans (t.1 _ g)
  have c : -1 ≤ stamp s n r ω w C y := (abs_le.mp (stamp_bound t.2.1)).1
  have i := (ind_mem (C.card ≤ M)).1
  have e : 0 ≤ slip s n r ω C y := slip_nn
  have j := noise_nn (Fintype.card I)
  have p : 0 ≤ L / η := div_nonneg l v.le
  have rate := mul_le_mul_of_nonneg_right
    (show 2 ≤ chargeRate Q L η by unfold chargeRate; linarith) (add_nonneg e j)
  by_cases d : defect (physical s n ω) y r
  · have m : 1 ≤ slip s n r ω C y := (ind_true d).symm.le.trans slip_floor
    linarith only [m,rate,j,c,b',i,a]
  by_cases y' : r < C.card ∧ (tally s n ω y C).Nonempty
  · have m := t.2.2 _ _ (card_pos.mpr y'.2) (card_le_card (tally_sub d y'.1)) _ g
    have x := mul_le_mul_of_nonneg_left (ratio_good d y'.1 y'.2 v o) p
    rw [← mul_assoc,div_mul_cancel₀ _ v.ne'] at x
    rw [stamp,ite_eq_left y']
    unfold chargeRate
    linarith only [m,x,i,mul_nonneg (by linarith : 0 ≤ 2+Q) (add_nonneg e j)]
  rw [stamp,ite_eq_right y']
  by_cases m : C.card ≤ M
  · rw [ind_true m]
    linarith only [a,b',rate,e,j]
  have s' : r < C.card := u.trans_lt (lt_of_not_ge m)
  have x := (le_add_of_nonneg_right (abs_nonneg _)).trans (slip_report (C := C) d)
  rw [not_nonempty_iff_eq_empty.mp (fun p => y' ⟨s',p⟩),card_empty,Nat.cast_zero,zero_div,
    zero_sub,abs_neg,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (V_pos n).le)] at x
  have w' : 1 ≤ Q * slip s n r ω C y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left x q.le)
    rw [← mul_div_assoc,le_div_iff₀ (V_pos n),one_mul,mul_comm,← div_le_iff₀ q]
    exact z.le.trans (by exact_mod_cast Nat.lt_of_not_ge m)
  unfold chargeRate
  linarith only [a,b',i,w',mul_nonneg (by linarith : 0 ≤ 2+L/η*2) e,
    mul_nonneg (by linarith : 0 ≤ 2+Q+L/η*2) j]

end Marks

end PD3
