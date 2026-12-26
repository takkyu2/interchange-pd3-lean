module

public import PD3.Fluctuations

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s C A H B : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}
  {W : Finset I → ℕ → ℝ}
variable {x : I → Point 3 n}

/-- Every pin contributes once, even on a cycle with just one pin.
Repeated labels at the same location give only one pin. -/
def pinnedZ (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) :=
  Pin.quad s n 0 ω ((pins x).image Subtype.val)

def oneArc (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) (a : Point 3 n) :=
  tailFlow (physical s n ω) (pins x) (fun z => (lift s n ω z.val 0:ℝ)) a ^ 2 / V n

omit [DecidableEq I] in
theorem pinSum (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) :
    pinnedZ s n ω x = ∑ a ∈ pins x, oneArc s n ω x a := by
  rw [pinnedZ,Pin.fixed_quad,arcSquares,sum_div]; rfl

omit [DecidableEq I] in
theorem oneArc_nn (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) (a : Point 3 n) :
    0 ≤ oneArc s n ω x a := div_nonneg (sq_nonneg _) (V_pos n).le

omit [DecidableEq I] in
theorem pin_entry (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) (i : I) :
    entries s n ω x i^2 = oneArc s n ω x (x ((order (physical s n ω) x).symm i)) := by
  simp only [entries,receipt,outgoing,reward,paid,flow,actual,oneArc,tailFlow,
    ← sum_div,div_pow,Real.sq_sqrt (V_pos n).le]

omit [DecidableEq I] in
theorem pinnedZ_range (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) :
    pinnedZ s n ω x ∈ Set.Icc 0 ((Fintype.card I:ℝ)*crest s n ω) := by
  rw [pinSum]
  refine ⟨sum_nonneg (fun _ _ => oneArc_nn ..),?_⟩
  have b (a) (h : a ∈ pins x) : oneArc s n ω x a ≤ crest s n ω := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have u := entries_sq s n ω x (order (physical s n ω) x i)
    rwa [pin_entry,Equiv.symm_apply_apply] at u
  refine (sum_le_sum b).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have u : (pins x).card ≤ Fintype.card I := card_image_le.trans (card_univ.le)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) (crest_nn ..)

omit [DecidableEq I] in
theorem Z_all (p : Injective x) (s : ℝ) (ω : Ω) :
    Z univ (entries s n ω x) = pinnedZ s n ω x := by
  rw [pinSum,pins,sum_image p.injOn]
  unfold Z
  simp only [pin_entry]
  exact Equiv.sum_comp (order (physical s n ω) x).symm (fun i => oneArc s n ω x (x i))


omit [DecidableEq I] in
theorem inactive_entry (d : ¬defect (physical s n ω) x r) {i : I}
    (h : i ∉ liveSet s n ω r x) :
    entries s n ω x i ^ 2 ≤ shortCrest s n r ω := by
  have a := (stable_roster d).1.2 i h
  have e : (order (physical s n ω) x).symm i = i :=
    (Equiv.symm_apply_eq _).mpr a.symm
  have l : lag (physical s n ω) (pins x) (x i)+1 ≤ r := lt_of_not_ge (mt mem_roster.mpr h)
  have q := initial_long («π» := physical s n ω) (pinned x i)
  have b := (actual_time s n ω (x i) (lag (physical s n ω) (pins x) (x i)+1)).mp
    (by simpa using q)
  have z := le_shortMax s n r 0 ω (x i).property (le_min l b)
  rw [entries,receipt,e,outgoing,reward,actual_paid,div_pow,Real.sq_sqrt (V_pos n).le,shortCrest]
  exact div_le_div_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) z 2) (V_pos n).le

omit [DecidableEq I] in
theorem Z_range (S : Finset I) (s : ℝ) (n : ℕ) (ω : Ω) (x : I → Point 3 n) :
    Z S (entries s n ω x) ∈ Set.Icc 0 ((Fintype.card I:ℝ)*crest s n ω) := by
  refine ⟨Z_nn ..,(sum_le_sum (fun i (_ : i ∈ S) => entries_sq s n ω x i)).trans ?_⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ S)) (crest_nn ..)

theorem pin_difference (s : ℝ) (n r : ℕ) (ω : Ω) (x : I → Point 3 n) :
    |pinnedZ s n ω x - Z (liveSet s n ω r x) (entries s n ω x)| ≤
      (Fintype.card I:ℝ) * (shortCrest s n r ω +
        crest s n ω * ind (defect (physical s n ω) x r)) := by
  by_cases d : defect (physical s n ω) x r
  · rw [ind_true d,mul_one,mul_add]
    obtain ⟨a,b⟩ := pinnedZ_range s n ω x
    obtain ⟨c,e⟩ := Z_range (liveSet s n ω r x) s n ω x
    refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) (short_bounds s n r ω).1))
    rw [abs_le]
    constructor <;> linarith only [a,b,c,e]
  rw [ind_false d,mul_zero,add_zero,← Z_all (stable_roster d).1.1,Z,Z,
    ← sum_sdiff_eq_sub (subset_univ _),abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]
  refine (sum_le_sum (fun i h => inactive_entry d (mem_sdiff.mp h).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (short_bounds ..).1

end Marks

end PD3
