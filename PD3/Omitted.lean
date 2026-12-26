module

public import PD3.TrackTotal

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
variable {s : ℝ} {k j n r m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {ω : Ω} {y : I → Point 3 n}

def touchedBy (n r : ℕ) (ρ : Loc → Loc) (y : I → Point 3 n) (C : Finset Loc) :=
  r < C.card ∧ (univ.filter fun i => orbitIn (sites 3 n) ρ (y i).val = C).Nonempty

abbrev touched (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :=
  touchedBy n r (box s n ω) y

def signedPart (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :=
  ∑ C ∈ (loops s n ω).filter (touched s n r ω y), cycleEnd s n ω C

def omitted (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :=
  ∑ C ∈ (loops s n ω).filter (fun C => ¬touched s n r ω y C), cycleEnd s n ω C

omit [DecidableEq I] in
theorem signed_zero (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :
    signedPart s n r ω y + omitted s n r ω y = 0 := by
  rw [signedPart,omitted,sum_filter_add_sum_filter_not]
  have h := congrFun (total_D s n ω) 0
  rw [Finset.sum_apply] at h
  simp only [cycleEnd,← sum_div,← Int.cast_sum,h,Pi.zero_apply,Int.cast_zero,zero_div]

omit [DecidableEq I] in
theorem signed_exact (d : ¬defect (physical s n ω) y r) :
    T (liveSet s n ω r y) (entries s n ω y) = signedPart s n r ω y := by
  let J (i : I) := classAt s n ω (y i)
  have p (i : I) (_ : i ∈ liveSet s n ω r y) : J i ∈ loops s n ω :=
    mem_image_of_mem _ (y i).property
  rw [T,← sum_fiberwise_of_maps_to p,signedPart,sum_filter]
  refine sum_congr rfl fun C _ => ?_
  unfold J
  rw [fibre_live d]
  by_cases a : r < C.card
  · rw [ite_eq_left a]
    by_cases f : (tally s n ω y C).Nonempty
    · rw [ite_eq_left (show touched s n r ω y C from ⟨a,f⟩)]
      obtain ⟨i,e⟩ := f
      have q := (stable_roster d).1.1
      have t := entry_total (s := s) (n := n) (ω := ω) q i
      rw [(mem_filter.mp e).2] at t
      exact t
    rw [ite_eq_right (show ¬touched s n r ω y C from fun l => f l.2),not_nonempty_iff_eq_empty.mp f,sum_empty]
  rw [ite_eq_right a,ite_eq_right (show ¬touched s n r ω y C from fun l => a l.1),sum_empty]

omit [DecidableEq I] in
theorem touched_card (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :
    ((loops s n ω).filter (touched s n r ω y)).card ≤ Fintype.card I := by
  refine le_trans (card_le_card (t := univ.image (fun i => classAt s n ω (y i))) ?_)
    (card_image_le.trans_eq (card_univ))
  intro C h
  obtain ⟨i,t⟩ := (mem_filter.mp h).2.2
  exact mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp t).2⟩

omit [DecidableEq I] in
theorem omitted_bound (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :
    (omitted s n r ω y)^2 ≤ (Fintype.card I:ℝ) * Phi s n ω := by
  rw [show omitted s n r ω y = -signedPart s n r ω y by linarith [signed_zero s n r ω y],
    neg_sq,signedPart]
  have a := sum_mul_sq_le_sq_mul_sq ((loops s n ω).filter (touched s n r ω y))
    (fun _ => (1:ℝ)) (cycleEnd s n ω)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,cycleEnd_sq] at a
  refine a.trans ?_
  exact mul_le_mul (Nat.cast_le.mpr (touched_card ..)) (part_le_Phi ..)
    (sum_nonneg fun _ _ => energy_nonneg ..) (Nat.cast_nonneg _)

omit [DecidableEq I] in
theorem T_bound (s : ℝ) (n r : ℕ) (ω : Ω) (y : I → Point 3 n) :
    (T (liveSet s n ω r y) (entries s n ω y))^2 ≤ (Fintype.card I:ℝ)^2 * crest s n ω := by
  have h : |T (liveSet s n ω r y) (entries s n ω y)| ≤
      (Fintype.card I:ℝ) * Real.sqrt (crest s n ω) := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ =>
      (show |entries s n ω y i| ≤ Real.sqrt (crest s n ω) from
        Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact entries_sq s n ω y i))).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Real.sqrt_nonneg _)
  have g := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt (crest_nn ..)] at g

def missedAt (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :=
  (batch I (Point 3 n)).E (fun y => omitted s n r ω y ^ 2)

def missedCost (s : ℝ) (n r m : ℕ) :=
  ∫ ω, missedAt (Fin m) s n r ω ∂law 3 s

variable (I) in
theorem missedAt_bound (s : ℝ) (n r : ℕ) (ω : Ω) :
    missedAt I s n r ω ∈ Set.Icc (0:ℝ) (Fintype.card I * Phi s n ω) :=
  ⟨Law.nonneg_E _ (fun _ => sq_nonneg _),
   (Law.mono _ (omitted_bound s n r ω)).trans_eq (Law.const ..)⟩

variable (I) in
theorem missedAt_int (hs : 0 < s) (n r : ℕ) :
    Integrable (missedAt I s n r) (law 3 s) := by
  have a : Measurable (missedAt I s n r) := measurable_obs s n fun cs ρ g =>
    (batch I (Point 3 n)).E fun x =>
      (∑ C ∈ cs.filter (fun C => ¬touchedBy n r ρ x C),
        (((∑ z ∈ C, g z) 0:ℤ):ℝ) / Real.sqrt (V n))^2
  refine ((Phi_integrable hs n).const_mul (Fintype.card I:ℝ)).mono' a.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (missedAt_bound ..).1]
  exact (missedAt_bound ..).2

end Marks

end PD3
