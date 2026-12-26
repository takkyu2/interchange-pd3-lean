module

public import PD3.RootCrest

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Dyadic
open Real Pin TraceArc Gap.Wind
variable {s : ℝ} {n t j i : ℕ} {x : Loc} {ω : Ω}


theorem root_int (hs : 0 < s) (t : ℕ) (hx : x ∈ sites 3 n) :
    Integrable (rootMax s n t x) (law 3 s) := by
  refine (integrable_finsetSum (range (t+1))
    (fun j _ => site_int hs n (j-1) j hx)).mono' (root_meas ..).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (root_nn ..)]
  refine sup'_le _ _ fun j h => single_le_sum (f := fun i => siteTerm s n (i-1) i x ω) (fun i _ => ?_) h
  unfold siteTerm timeSq
  split <;> positivity

theorem root_avg_int (hs : 0 < s) (n t : ℕ) :
    Integrable (rootAverage s n t) (law 3 s) :=
  (integrable_finsetSum _ fun _ h => root_int hs t h).div_const _

def wordMax (n t : ℕ) (x : Loc) (w : List Bond3) :=
  (range (t+1)).sup' (included t) (fun j =>
    if Long (execute n w) x (j-1) then (wordTrace n w x j 0:ℝ)^2 else 0)

theorem max_word_sum (k t : ℕ) (hx : x ∈ sites 3 n) :
    (∑ w ∈ words (bonds 3 n) k, wordMax n t x w) =
      ∑ w ∈ words (bonds 3 n) k, wordMax n t 0 w := by
  obtain ⟨p,rfl,hp⟩ := move_origin hx
  have a := sum_reindex (words (bonds 3 n) k) (List.map (bondMap p))
    (List.map_injective_iff.mpr (bondMap p).injective)
    (fun _ h => map_mem_words hp h) (wordMax n t (p 0))
  refine a.symm.trans (sum_congr rfl fun w hw => ?_)
  have b := (mem_words.mp hw).2
  simp only [wordMax,execute,hp.long_iff b,translated_trace hp b]
  rfl

theorem root_origin (hs : 0 < s) (t : ℕ) (hx : x ∈ sites 3 n) :
    (∫ ω, rootMax s n t x ω ∂law 3 s) = ∫ ω, rootMax s n t 0 ω ∂law 3 s := by
  have e (z : Loc) : rootMax s n t z = fun ω => wordMax n t z (history s n ω) := by
    funext ω
    simp only [rootMax,siteTerm,timeSq,wordMax,wordTrace,S,box_word]
    rfl
  have d : Pairwise (Disjoint on PD3.block s n) := by
    intro a b h
    exact Set.disjoint_left.mpr fun _ r q => h (r.symm.trans q)
  have a (z) (hz : z ∈ sites 3 n) := hasSum_integral_iUnion (block_measurable s n) d
    ((root_int hs t hz).integrableOn)
  have all : (⋃ i, PD3.block s n i) = Set.univ := by ext; simp [PD3.block]
  simp only [all,setIntegral_univ,e] at a
  rw [e,e]
  refine (a x hx).unique ((a 0 (center_mem n)).congr_fun fun i => ?_)
  rw [(block_integral hs n i (wordMax n t x)).2,(block_integral hs n i (wordMax n t 0)).2,
    max_word_sum i t hx]

end Dyadic

end PD3
