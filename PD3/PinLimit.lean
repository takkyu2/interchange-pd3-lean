module

public import PD3.PinCorrection
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin

variable {s p : ℝ} {t : ℕ → ℕ}

/-- Termwise bounds for fixed pin density. They use a quadratic bound on
the displacement and leave the density dependence explicit. -/
theorem geometrically_summable {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (c : ℝ) :
    Summable (fun j : ℕ => q^j * (((j+1:ℕ):ℝ)^2 * c)) := by
  have h := hasSum_sq_mul_geometric_of_norm_lt_one
    (show ‖q‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos hq.1]; exact hq.2)
  have a := ((summable_nat_add_iff 1).mpr h.summable).mul_right (c/q)
  refine a.congr fun j => ?_
  rw [pow_succ q j]
  have := hq.1
  field_simp

theorem volume_grows : Tendsto volumeN atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_id
  exact (Nat.le_add_right n 3).trans (Nat.le_self_pow (by decide) _)

def averaged (s p : ℝ) (n t b : ℕ) :=
  ∑ j ∈ range (volumeN n), (1-p)^j * before s n (max t (j+b)) (j+1)

def geometric (s p : ℝ) := ∑' j : ℕ, (1-p)^j * rawSecond s (j+1)

theorem averaged_limit (hs : 0 < s) (hp : p ∈ Set.Ioo 0 1) (ht : subSide t)
    (hd : Tendsto t atTop atTop) (b : ℕ) :
    Tendsto (fun n => averaged s p n (t n) b) atTop (𝓝 (geometric s p)) := by
  let q := 1-p
  have hq : q ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩
  let f := fun n j => if j < volumeN n then
    q^j * before s n (max (t n) (j+b)) (j+1) else 0
  have e (n) : averaged s p n (t n) b = ∑' j, f n j := by
    rw [tsum_eq_sum (s := range (volumeN n)) (fun j hj => ite_eq_right (mt mem_range.mpr hj))]
    exact sum_congr rfl fun j hj => (ite_eq_left (mem_range.mp hj)).symm
  simp_rw [e]
  refine tendsto_tsum_of_dominated_convergence (f := f)
    (geometrically_summable hq (2*jumpExp s)) ?_ (Eventually.of_forall fun n j => ?_)
  · intro j
    have a : Tendsto (fun n => before s n (t n) (j+1)) atTop (𝓝 (rawSecond s (j+1))) :=
      infinite_power_limit hs ht hd (j+1) 2 0
    refine (a.const_mul (q^j)).congr' ?_
    filter_upwards [hd.eventually (eventually_ge_atTop (j+b)),
      volume_grows.eventually (eventually_gt_atTop j)] with n hn hv
    simp [f,hv,max_eq_left hn]
  unfold f
  split
  · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq.1.le _) (before_nonneg ..))]
    exact mul_le_mul_of_nonneg_left (before_le hs ..) (pow_nonneg hq.1.le _)
  rw [norm_zero]
  exact mul_nonneg (pow_nonneg hq.1.le _)
    ((before_nonneg s n 0 (j+1)).trans (before_le hs ..))

theorem adjustment (hs : 0 < s) (p : ℝ) (n t : ℕ) :
    (∫ ω, corr s p n t ω ∂law 3 s) =
      p*(1-p) * (averaged s p n t 0 - averaged s p n t 1) := by
  rw [corr_formula hs,averaged,averaged,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ,add_zero]
  ring

theorem corr_limit (hs : 0 < s) (hp : p ∈ Set.Ioo 0 1) (ht : subSide t)
    (hd : Tendsto t atTop atTop) :
    Tendsto (fun n => ∫ ω, corr s p n (t n) ω ∂law 3 s) atTop (𝓝 0) := by
  have a := ((averaged_limit hs hp ht hd 0).sub (averaged_limit hs hp ht hd 1)).const_mul
    (p*(1-p))
  rw [sub_self,mul_zero] at a
  simp_rw [adjustment hs]
  exact a

theorem mean_limit (hs : 0 < s) (hp : p ∈ Set.Ioo 0 1) (ht : subSide t)
    (hd : Tendsto t atTop atTop) :
    Tendsto (fun n => mean s p n (t n)) atTop (𝓝 (p^2 * geometric s p)) := by
  have a := ((averaged_limit hs hp ht hd 0).const_mul (p^2)).add (corr_limit hs hp ht hd)
  rw [add_zero] at a
  refine a.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [equation_four hs ⟨hp.1.le,hp.2.le⟩]
  simp only [averaged,mul_sum,add_zero,mul_assoc]

end Pin

end PD3
