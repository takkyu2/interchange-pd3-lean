module

public import PD3.LogNegligible

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s : ℝ} {n r : ℕ} {ω : Ω}
  {I : Type} [Fintype I] [DecidableEq I] {W : Finset I → ℕ → ℝ}

def snapAt (s : ℝ) (n r : ℕ) (W : Finset I → ℕ → ℝ) (ω : Ω) :=
  (batch I (Point 3 n)).E fun x => snapped s n ω r x (W (liveSet s n ω r x))

def mixAt (s : ℝ) (n r : ℕ) (W : Finset I → ℕ → ℝ) (ω : Ω) :=
  (batch I (Point 3 n)).E fun x =>
    let S := liveSet s n ω r x
    (shuffle S).E (fun ρ => moment S (W S) ρ (entries s n ω x))

def errorAt (s : ℝ) (n r : ℕ) (W : Finset I → ℕ → ℝ) (ω : Ω) :=
  mixAt s n r W ω - snapAt s n r W ω - orderGap s n r (gridPay W) ω

omit [DecidableEq I] in
theorem snapped_le (x : I → Point 3 n) {w : ℕ → ℝ} (h : ∀ k, |w k| ≤ 1) :
    |snapped s n ω r x w| ≤ Phi s n ω := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun C _ => ?_)
  split
  · rw [abs_mul,abs_of_nonneg (energy_nonneg ..)]
    exact mul_le_of_le_one_left (energy_nonneg ..) (h _)
  rw [abs_zero]
  exact energy_nonneg ..

omit [DecidableEq I] in
theorem entries_moment (x : I → Point 3 n) (σ : Equiv.Perm I)
    (S : Finset I) {w : ℕ → ℝ} (h : ∀ k, |w k| ≤ 1) :
    |moment S w σ (entries s n ω x)| ≤ (Fintype.card I:ℝ)^2 * crest s n ω := by
  have a (i) : |entries s n ω x i| ≤ Real.sqrt (crest s n ω) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact entries_sq ..)
  exact (moment_bd S σ h a).trans_eq (by rw [Real.sq_sqrt (crest_nn ..)])

theorem error_bound (h : ∀ S k, |W S k| ≤ 1) (s : ℝ) (n r : ℕ) (ω : Ω) :
    |errorAt s n r W ω| ≤
      ((Fintype.card I:ℝ)^2*crest s n ω + Phi s n ω) * failure I s n r ω := by
  rw [errorAt,mixAt,snapAt,gap_formula,← Law.sub,← Law.sub,
    failure,Law.prob,← Law.const_mul]
  refine abs_mean _ fun x => ?_
  let S := liveSet s n ω r x
  let σ := order (physical s n ω) x
  let f (ρ) := moment S (W S) ρ (entries s n ω x)
  change |(shuffle S).E f - snapped s n ω r x (W S) - ((shuffle S).E f - f σ)| ≤ _
  rw [sub_sub_sub_cancel_left]
  by_cases d : defect (physical s n ω) x r
  · rw [ind_true d,mul_one]
    exact (abs_sub ..).trans (add_le_add (entries_moment x σ S (h _)) (snapped_le x (h _)))
  rw [ind_false d,mul_zero,show f σ = _ from snap_exact d (W S),sub_self,abs_zero]

theorem mix_bound (h : ∀ S k, |W S k| ≤ 1) (s : ℝ) (n r : ℕ) (ω : Ω) :
    |mixAt s n r W ω| ≤ (Fintype.card I:ℝ)^2 * crest s n ω :=
  (abs_mean _ fun x => (abs_mean _ fun ρ =>
    entries_moment x ρ (liveSet s n ω r x) (h _)).trans_eq (Law.const ..)).trans_eq (Law.const ..)

theorem snap_bound (h : ∀ S k, |W S k| ≤ 1) (s : ℝ) (n r : ℕ) (ω : Ω) :
    |snapAt s n r W ω| ≤ Phi s n ω :=
  (abs_mean _ fun x => snapped_le x (h (liveSet s n ω r x))).trans_eq (Law.const ..)

theorem snap_int (hs : 0 < s) (h : ∀ S k, |W S k| ≤ 1) (n r : ℕ) :
    Integrable (snapAt s n r W) (law 3 s) := by
  have a : Measurable (snapAt s n r W) := measurable_obs s n fun cs ρ g =>
    (batch I (Point 3 n)).E fun x =>
      let S := roster (restrictBox n ρ) x r
      let T (C : Finset Loc) := univ.filter fun i => orbitIn (sites 3 n) ρ (x i).val = C
      ∑ C ∈ cs, if r < C.card ∧ (T C).Nonempty then
        W S (T C).card * ((((∑ z ∈ C, g z) 0:ℤ):ℝ)^2 / V n) else 0
  exact (Phi_integrable hs n).mono' a.aestronglyMeasurable (ae_of_all _ fun ω =>
    by rw [Real.norm_eq_abs]; exact snap_bound h s n r ω)

theorem mix_int (hs : 0 < s) (h : ∀ S k, |W S k| ≤ 1) (n r : ℕ) :
    Integrable (mixAt s n r W) (law 3 s) := by
  have a : Measurable (mixAt s n r W) := measurable_obs s n fun _ ρ g =>
    (batch I (Point 3 n)).E fun x =>
      let S := roster (restrictBox n ρ) x r
      let v := receipt (restrictBox n ρ) x (fun z _ => (g z.val 0:ℝ) / Real.sqrt (V n))
      (shuffle S).E (fun σ => moment S (W S) σ v)
  exact ((crest_int hs n).const_mul ((Fintype.card I:ℝ)^2)).mono'
    a.aestronglyMeasurable (ae_of_all _ fun ω =>
      by rw [Real.norm_eq_abs]; exact mix_bound h s n r ω)

end Marks

end PD3
