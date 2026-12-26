module

public import PD3.PinIdentity
public import PD3.VarianceGrowth

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin

variable {s p : ℝ}

theorem time_meas (s : ℝ) (n k : ℕ) (x : Loc) : Measurable (timeSq s n k x) :=
  measurable_obs s n fun _ f l =>
    (((∑ i ∈ range k, l (f^[i] x)) 0 : ℤ) : ℝ)^2

theorem site_eq (s : ℝ) (n t k : ℕ) (x : Loc) :
    siteTerm s n t k x = {ω | Long (box s n ω) x t}.indicator (timeSq s n k x) := rfl

theorem site_int (hs : 0 < s) (n t k : ℕ) {x : Loc} (hx : x ∈ sites 3 n) :
    Integrable (siteTerm s n t k x) (law 3 s) := by
  rw [site_eq]
  apply Integrable.indicator _ (measurable_long (measurable_box s n) x t)
  refine ((peak_moment hs n 0 2).1.const_mul ((k:ℝ)^2)).mono'
    (time_meas s n k x).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have a := pow_le_pow_left₀ (abs_nonneg _) (S_bound (s := s) (ω := ω) hx k 0) 2
  rw [sq_abs,mul_pow] at a
  rw [timeSq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact a

def before (s : ℝ) (n t k : ℕ) :=
  ∫ ω in surviving s n t, boxX s n k 0 ω ^ 2 ∂law 3 s

theorem site_expect (hs : 0 < s) (n t k : ℕ) {x : Loc} (hx : x ∈ sites 3 n) :
    (∫ ω, siteTerm s n t k x ω ∂law 3 s) = before s n t k := by
  let F := fun y : ℕ → Loc => (y k 0 : ℝ)^2
  let g := fun z w => atSite n t 0 F w z
  have e (z : Loc) : siteTerm s n t k z = fun ω => g z (history s n ω) := by
    funext ω
    have h : shiftedTrace 0 (wordTrace n (history s n ω) z) =
        wordTrace n (history s n ω) z := shifted_zero (by simp [wordTrace])
    simp only [g,atSite,h,siteTerm,timeSq,F,wordTrace,S,box_word]
    rfl
  have d : Pairwise (Disjoint on block s n) := by
    intro a b h
    exact Set.disjoint_left.mpr fun _ r q => h (r.symm.trans q)
  have a (z) (hz : z ∈ sites 3 n) := hasSum_integral_iUnion (block_measurable s n) d
    ((site_int hs n t k hz).integrableOn)
  have all : (⋃ i, block s n i) = Set.univ := by ext; simp [block]
  simp only [all,setIntegral_univ,e] at a
  have b : before s n t k = ∫ ω, siteTerm s n t k 0 ω ∂law 3 s := by
    rw [before,← integral_indicator (surviving_meas s n t)]
    rfl
  rw [b,e,e]
  refine (a x hx).unique ((a 0 (center_mem n)).congr_fun fun i => ?_)
  rw [(block_integral hs n i (g x)).2,(block_integral hs n i (g 0)).2]
  unfold g
  rw [homogeneous_trace n t i 0 F hx]

def spaceAvg (s : ℝ) (n t k : ℕ) (ω : Ω) :=
  (∑ x ∈ sites 3 n, siteTerm s n t k x ω)/V n

theorem avg_int (hs : 0 < s) (n t k : ℕ) :
    Integrable (spaceAvg s n t k) (law 3 s) :=
  (integrable_finsetSum _ (fun _ hx => site_int hs n t k hx)).div_const _

theorem avg_expect (hs : 0 < s) (n t k : ℕ) :
    (∫ ω, spaceAvg s n t k ω ∂law 3 s) = before s n t k := by
  unfold spaceAvg
  rw [integral_div,integral_finsetSum _ (fun _ hx => site_int hs n t k hx),
    sum_congr rfl (fun _ hx => site_expect hs n t k hx),sum_const,nsmul_eq_mul,size_eq]
  exact mul_div_cancel_left₀ _ (V_pos n).ne'

theorem before_nonneg (s : ℝ) (n t k : ℕ) : 0 ≤ before s n t k :=
  integral_nonneg fun _ => sq_nonneg _

theorem before_le (hs : 0 < s) (n t k : ℕ) :
    before s n t k ≤ (k:ℝ)^2 * (2 * jumpExp s) := by
  apply le_trans (setIntegral_le_integral (boxX_int hs n k 2 0)
    (Eventually.of_forall fun _ => sq_nonneg _))
  have a := travel_moments hs n k 2 (by decide)
  have b := (integral_mono (boxX_int hs n k 2 0) a.1 fun ω => by
    change boxX s n k 0 ω ^ 2 ≤ _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((coord_radius ..).trans
      (Nat.cast_le.mpr (radius_S s n k ω))) _).trans a.2
  simpa [Nat.factorial] using b

end Pin

end PD3
