module

public import PD3.PrefixUpper

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open MeshLift Current Toth34.Route
set_option synthInstance.maxSize 512
variable {s p : ℝ} {n j : ℕ} {ω : Ω}

/-- The spatial mean uses every start, including a closing step. -/
def frozen (s : ℝ) (n t : ℕ) (ω : Ω) := spaceAvg s n (t-1) t ω

def frozenTotal (s : ℝ) (n t : ℕ) (ω : Ω) :=
  ∑ j ∈ range t, frozen s n (j+1) ω

theorem space_nonneg (s : ℝ) (n t j : ℕ) (ω : Ω) : 0 ≤ spaceAvg s n t j ω := by
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (V_pos n).le
  unfold siteTerm timeSq
  split <;> positivity

theorem frozen_zero (s : ℝ) (n : ℕ) (ω : Ω) : frozen s n 0 ω = 0 := by
  simp [frozen,spaceAvg,siteTerm,timeSq,S]

theorem frozen_charge (s : ℝ) (n t : ℕ) (ω : Ω) :
    ((t:ℝ)+1) * frozen s n t ω ≤ 4 * frozenTotal s n t ω := by
  have b (j) (hj : j ∈ range (t+1)) :
      frozen s n t ω ≤ 2 * (frozen s n j ω + frozen s n (t+1-1-j) ω) := by
    have y := space_split s n ω j (t+1-1-j)
    rw [show j+(t+1-1-j) = t by have := mem_range.mp hj; omega] at y
    exact y
  have a := sum_le_sum b
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_range_reflect (fun i => frozen s n i ω),
    sum_range_succ',frozen_zero,add_zero] at a
  push_cast at a
  unfold frozenTotal
  linarith only [a]

theorem frozen_stop (s : ℝ) {t : ℕ} (u : 0 < t) (l : t ≤ volumeN n) (ω : Ω) :
    frozenTotal s n t ω ≤ (8*(t:ℝ)^2) * cost s (stopping t) n 0 ω := by
  have p := stop_mem u
  let f (j : ℕ) := stopping t ^ 2 * (1-stopping t)^j * spaceAvg s n (max 0 j) (j+1) ω
  have fn (j) : 0 ≤ f j := mul_nonneg
    (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr p.2) _)) (space_nonneg ..)
  have v : ∑ j ∈ range t, f j ≤ cost s (stopping t) n 0 ω := by
    rw [finite_identity s p]
    exact le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (range_mono l)
      (fun j _ _ => fn j)) (corr_nn p s n 0 ω)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  simp only [f,zero_le,max_eq_right,frozen,Nat.add_sub_cancel]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (space_nonneg ..) (stop_weight u (mem_range.mp hj))

theorem frozen_le (s : ℝ) {t : ℕ} (u : 0 < t) (l : t ≤ volumeN n) (ω : Ω) :
    frozen s n t ω ≤ 32*(t:ℝ)*cost s (stopping t) n 0 ω := by
  have a : 0 ≤ frozen s n t ω := space_nonneg ..
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr u : (0:ℝ) < t)
  linarith only [a,frozen_charge s n t ω,frozen_stop s u l ω]

end Pin

namespace Pin
open MeshLift Current Toth34.Route
set_option synthInstance.maxSize 512
variable {s p : ℝ} {n j : ℕ} {ω : Ω}

def sampleCost (s p : ℝ) (n k : ℕ) (ω : Ω) :=
  (chooseSet (Point 3 n) p).E fun P => (actualScatter s 0 P ω / V n)^k

theorem sample_nn (s p : ℝ) (n k : ℕ) (ω : Ω) : 0 ≤ sampleCost s p n k ω :=
  Law.nonneg_E _ fun _ => pow_nonneg (div_nonneg (scatter_nonneg ..) (V_pos n).le) k

theorem sample_power (s p : ℝ) (n k : ℕ) (ω : Ω) :
    sampleCost s p n 1 ω ^ k ≤ sampleCost s p n k ω := by
  let μ := chooseSet (Point 3 n) p
  let f (P : Finset (Point 3 n)) := actualScatter s 0 P ω / V n
  have v := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := univ) (w := μ.mass) (p := f)
    (fun P _ => μ.nonneg P) μ.norm
    (fun P _ => show 0 ≤ f P from div_nonneg (scatter_nonneg ..) (V_pos n).le)
  simp only [sampleCost,pow_one]
  exact v

theorem sample_stats (hs : 0 < s) (p : ℝ) (n k : ℕ) :
    Integrable (sampleCost s p n k) (law 3 s) ∧
      (∫ ω, sampleCost s p n k ω ∂law 3 s) =
        (chooseSet (Point 3 n) p).E fun P =>
          (∫ ω, actualScatter s 0 P ω ^ k ∂law 3 s) / V n ^ k := by
  let μ := chooseSet (Point 3 n) p
  have v (P : Finset (Point 3 n)) :
      Integrable (fun ω => μ.mass P * (actualScatter s 0 P ω / V n)^k) (law 3 s) := by
    simp only [div_pow]
    exact (((power_limit hs 0 P k).1).div_const _).const_mul _
  unfold sampleCost Law.E
  refine ⟨integrable_finsetSum _ (fun P _ => v P),?_⟩
  rw [integral_finsetSum _ (fun P _ => v P)]
  simp only [integral_const_mul,div_pow,integral_div,μ]

theorem frozen_sample (s : ℝ) {t : ℕ} (u : 0 < t) (l : t ≤ volumeN n) (ω : Ω) :
    frozen s n t ω / t ≤ 32*sampleCost s (stopping t) n 1 ω := by
  rw [div_le_iff₀ (by positivity),mul_right_comm]
  refine (frozen_le s u l ω).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [sampleCost,pow_one]
  exact (chooseSet (Point 3 n) (stopping t)).mono
    (f := fun P => quad s n 0 ω (P.image Subtype.val)) (fixed_le s n ω)

end Pin

end PD3
