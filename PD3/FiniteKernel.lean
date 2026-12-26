module

public import PD3.MeshCost

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open Gap Gap.Wind
set_option synthInstance.maxSize 512
variable {s z : ℝ} {n t a b m M j k : ℕ}

open Real Marks
variable {r C H : ℝ} {u v : ℕ → ℝ}

def clippedMoment (s : ℝ) (n t : ℕ) :=
  if t ≤ volumeN n then arcMoment s n t else 0

theorem finite_kernel (s : ℝ) (n m : ℕ) :
    finiteAbel s (1/m) n = Abel.geometric (clippedMoment s n) m := by
  rw [finiteAbel,averaged,Abel.geometric,tsum_eq_sum (s := range (volumeN n))]
  · congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [clippedMoment,ite_eq_left (show j+1 ≤ volumeN n from mem_range.mp hj),
      arcMoment,add_zero,max_eq_right (Nat.zero_le j),Nat.add_sub_cancel,mul_comm]
    rfl
  intro j hj
  rw [clippedMoment,ite_eq_right (by rw [mem_range] at hj; omega),zero_mul]

theorem finite_kernel_compare (hs : 0 < s) (p : 1 < m) (w : 0 ≤ H) (fit : M ≤ volumeN n)
    (d : ∀ t, 0 < t → t ≤ M → |before s n (t-1) t - stoppedSecond s t| ≤ H) :
    |finiteAbel s (1/m) n - Abel.geometric (stoppedSecond s) m| ≤
      H/m + 16*(2*jumpExp s)*m*exp (-(M:ℝ)/(2*m)) := by
  have e : 0 ≤ jumpExp s := (exp_pos _).le
  rw [finite_kernel]
  refine mesh_transfer p (by positivity) w ?_
    (fun t => ⟨integral_nonneg fun _ => sq_nonneg _,stopped_le hs t⟩) ?_
  · intro t
    unfold clippedMoment
    split
    · exact ⟨before_nonneg ..,before_le hs ..⟩
    exact ⟨le_rfl,by positivity⟩
  intro j hj
  rw [clippedMoment,ite_eq_left (le_trans (by omega : j+1 ≤ M) fit)]
  exact d _ (Nat.succ_pos _) hj

theorem diagonal_correction :
    ∀ᶠ s : ℝ in atTop, ∀ (N : ℕ → ℕ) (p : ℕ → ℝ), Tendsto N atTop atTop →
      (∀ᶠ m in atTop, p m ∈ Set.Ioc 0 1 ∧ sideR (N m) ≤ p m * V (N m)) →
      Tendsto (fun m => Pin.mean s (p m) (N m) 0 - finiteAbel s (p m) (N m)) atTop (𝓝 0) := by
  filter_upwards [choose_short,snap_reorders,Marks.winding_slow,eventually_gt_atTop 0]
    with s c r w hs
  obtain ⟨R,k,a,_⟩ := r
  have t : Polylog (fun n => ∫ ω, Phi s n ω ∂law 3 s) := by simpa only [pow_one] using w 1
  obtain ⟨Q,M,h,d,z⟩ := c _ (slow_const 1) k R a
  have y := (PowerDecay.inv (f := sideR) 1 (by decide)
    (by simp)).prod (((slow_const 4).mul h).mul t)
  have v := z.add y.limit
  simp only [one_mul,zero_add] at v
  intro N p u b
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (v.comp u)
  filter_upwards [b,u.eventually d] with m j i
  rw [Real.norm_eq_abs,comp_apply]
  refine (equation_four_cap hs j.1 i.1 i.2.2).trans (add_le_add le_rfl ?_)
  rw [mul_right_comm,← one_div]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sideR_pos _) j.2)
    (mul_nonneg (mul_nonneg (by norm_num) i.1.le) (integral_nonneg fun _ => Phi_nonneg ..))

theorem diagonal_decay {M : ℕ → ℕ} (C : ℝ)
    (v : ∀ᶠ m : ℕ in atTop, (m:ℝ)*logSide m ^ 2 ≤ M m) :
    Rapid (fun m => 16*C*m*exp (-(M m:ℝ)/(2*m))) := by
  have h : Moderate (fun m : ℕ => (m:ℝ)) :=
    mod_side.mono (Eventually.of_forall fun m => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Nat.le_add_right m 3))
  have z : ∀ᶠ m in atTop, logSide m ^ 2 ≤ (M m:ℝ)/m := by
    filter_upwards [v,eventually_gt_atTop 0] with m p t
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact p
  have b := (rapid_log_square (by norm_num : 0 < (1:ℝ)/2) z).prod
    ((mod_const (16*C)).mul h)
  convert b using 2
  rename_i m
  ring_nf



end Pin

end PD3
