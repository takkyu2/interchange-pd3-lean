module

public import PD3.PinOverflow

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open MeshLift Current Toth34.Route
set_option synthInstance.maxSize 512
variable {s p : ℝ} {n j : ℕ} {ω : Ω} {x : Point 3 n} {P : Finset (Point 3 n)}

open Gap.Wind Real
variable {a : ℝ}

theorem mean_uniform :
    ∀ᶠ s : ℝ in atTop, ∃ k : ℕ, ∀ᶠ n in atTop, ∀ p ∈ Set.Icc (0:ℝ) 1, mean s p n 0 ≤ logSide n ^ k := by
  filter_upwards [scatter_polylog,eventually_gt_atTop 0] with s y sp
  obtain ⟨k,z⟩ := y
  refine ⟨k,?_⟩
  filter_upwards [z] with n hn
  intro p _hp
  refine (mean_le_flux sp p n).trans ?_
  exact ((chooseSet (Point 3 n) p).mono (g := fun _ => logSide n ^ k)
    (fun A => hn A 0)).trans_eq (Law.const ..)

def stopping (t : ℕ) := 1/(2*(t:ℝ))

theorem stop_mem {t : ℕ} (h : 0 < t) : stopping t ∈ Set.Icc (0:ℝ) 1 := by
  have ht : (1:ℝ) ≤ t := by exact_mod_cast h
  exact ⟨by unfold stopping; positivity,(div_le_one (by positivity : 0 < 2*(t:ℝ))).mpr
    (by linarith)⟩

theorem quota_fit {t : ℕ} (h : 4*√(V n) ≤ t) : 4*(V n*stopping t) ≤ quota n := by
  have vp := V_pos n
  have t₀ : (0:ℝ) < t := lt_of_lt_of_le (by positivity) h
  rw [stopping,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),quota]
  nlinarith only [sq_sqrt vp.le,mul_le_mul_of_nonneg_right h (sqrt_nonneg (V n))]

theorem stop_weight {t : ℕ} (h : 0 < t) (e : j < t) :
    1 ≤ (8*(t:ℝ)^2) * (stopping t ^ 2 * (1-stopping t)^j) := by
  have k := stop_mem h
  have u := one_add_mul_le_pow (show (-2:ℝ) ≤ -stopping t by linarith [k.2]) j
  have a : (j:ℝ)*stopping t ≤ 1/2 := by
    rw [stopping,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [show (j:ℝ) ≤ t by exact_mod_cast e.le]
  have z : (1:ℝ)/2 ≤ (1-stopping t)^j := by
    rw [sub_eq_add_neg]
    linarith only [u,a]
  have b : 8*(t:ℝ)^2*stopping t^2 = 2 := by
    unfold stopping
    field_simp
    ring
  rw [← mul_assoc,b]
  linarith only [z]

theorem corr_nn (hp : p ∈ Set.Icc 0 1) (s : ℝ) (n t : ℕ) (ω : Ω) : 0 ≤ corr s p n t ω := by
  exact sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (mul_nonneg hp.1 (pow_nonneg (sub_nonneg.mpr hp.2) _))
      (Nat.cast_nonneg _)) (div_nonneg (sq_nonneg _) (V_pos _).le)

end Pin

end PD3
