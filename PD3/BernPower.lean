module

public import PD3.CardDeviation
public import PD3.PinSampled
public import PD3.PinComparison

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current MeshLift
namespace Marks
open Gap Gap.Wind Pin
set_option synthInstance.maxSize 512
variable {s K p : ℝ} {n d m : ℕ}

def costAt (s : ℝ) (n : ℕ) (P : Finset (Point 3 n)) (ω : Ω) :=
  Pin.quad s n 0 ω (P.image Subtype.val)

def costPower (s : ℝ) (n d : ℕ) (P : Finset (Point 3 n)) :=
  ∫ ω, costAt s n P ω ^ d ∂law 3 s

theorem costAt_nn (s : ℝ) (n : ℕ) (P : Finset (Point 3 n)) (ω : Ω) :
    0 ≤ costAt s n P ω := by
  rw [costAt,fixed_quad]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (V_pos n).le

theorem costAt_le (s : ℝ) (n d : ℕ) (P : Finset (Point 3 n)) (ω : Ω) :
    costAt s n P ω ^ d ≤ actualScatter s 0 P ω ^ d / V n ^ d := by
  rw [← div_pow]
  exact pow_le_pow_left₀ (costAt_nn ..) (fixed_le ..) _

theorem costAt_int (hs : 0 < s) (n d : ℕ) (P : Finset (Point 3 n)) :
    Integrable (fun ω => costAt s n P ω ^ d) (law 3 s) := by
  refine ((MeshLift.power_limit hs 0 P d).1.div_const (V n ^ d)).mono'
    ((quad_int hs n 0 _).aestronglyMeasurable.pow _) (ae_of_all _ fun ω => ?_)
  change ‖costAt s n P ω ^ d‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (costAt_nn ..) _)]
  exact costAt_le ..

theorem costPower_nn (s : ℝ) (n d : ℕ) (P : Finset (Point 3 n)) :
    0 ≤ costPower s n d P :=
  integral_nonneg fun _ => pow_nonneg (costAt_nn ..) _

theorem costPower_le (hs : 0 < s) (n d : ℕ) (P : Finset (Point 3 n)) :
    costPower s n d P ≤ (∫ ω, actualScatter s 0 P ω ^ d ∂law 3 s) / V n ^ d := by
  rw [← integral_div]
  exact integral_mono (costAt_int hs n d P)
    ((MeshLift.power_limit hs 0 P d).1.div_const _) (costAt_le s n d P)

theorem costPower_delete (hs : 0 < s) (n d : ℕ) (P : Finset (Point 3 n)) :
    ∑ x ∈ P, |costPower s n (d+1) (P.erase x) - costPower s n (d+1) P| ≤
      eraseRate d * costPower s n (d+1) P := by
  let f (x) (ω) := |costAt s n (P.erase x) ω ^ (d+1)-costAt s n P ω ^ (d+1)|
  have j (x) : Integrable (f x) (law 3 s) :=
    ((costAt_int hs n _ _).sub (costAt_int hs n _ _)).abs
  have u (x) (_ : x ∈ P) :
      |costPower s n (d+1) (P.erase x)-costPower s n (d+1) P| ≤ ∫ ω, f x ω ∂law 3 s := by
    rw [costPower,costPower,← integral_sub (costAt_int hs ..) (costAt_int hs ..)]
    exact abs_integral_le_integral_abs
  refine (sum_le_sum u).trans ?_
  rw [← integral_finsetSum P (fun x _ => j x),costPower,← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun x _ => j x))
    ((costAt_int hs ..).const_mul _) fun ω => ?_
  simp only [f,costAt,Pin.fixed_quad]
  exact erase_scaled _ _ _ (V_pos n) _

theorem costPower_uniform :
    ∀ᶠ s : ℝ in atTop, ∀ d : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop,
      let F := costPower s n (d+1)
      let A := eraseRate d * logSide n ^ k
      DeleteBound F A ∧ ∀ P, 0 ≤ F P ∧ F P ≤ A := by
  filter_upwards [scatter_moments,eventually_gt_atTop 0] with s a hs
  intro d
  obtain ⟨k,b⟩ := a d
  refine ⟨k,?_⟩
  filter_upwards [b] with n c
  have h (P) : costPower s n (d+1) P ≤ logSide n ^ k := (costPower_le hs ..).trans (c P 0)
  have z : 1 ≤ eraseRate d := by
    unfold eraseRate
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)) (one_le_pow₀ (by norm_num))
  refine ⟨fun P => (costPower_delete hs n d P).trans
    (mul_le_mul_of_nonneg_left (h P) (eraseRate_pos d).le),fun P => ⟨costPower_nn ..,?_⟩⟩
  exact (h P).trans (le_mul_of_one_le_left ((costPower_nn ..).trans (h P)) z)



end Marks

end PD3
