module

public import PD3.PinRemainder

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

theorem correction_small :
    ∀ᶠ s : ℝ in atTop, ∀ p : ℕ → ℕ → ℝ,
      (∀ᶠ q in atTop, ∀ᶠ n in atTop, p q n ∈ Set.Ioc 0 1) →
      BatchSmall (fun q n => 1/(p q n * V n)) →
      BatchSmall (fun q n => Pin.mean s (p q n) n 0 - finiteAbel s (p q n) n) := by
  filter_upwards [choose_short,snap_reorders,winding_slow,eventually_gt_atTop 0]
    with s c r w hs
  obtain ⟨R,k,a,_⟩ := r
  have t : Polylog (fun n => ∫ ω, Phi s n ω ∂law 3 s) := by simpa only [pow_one] using w 1
  intro p hp b u v
  obtain ⟨Q,M,h,d,z⟩ := c _ v.abs k R a
  filter_upwards [hp,b _ (v.abs.mul (((slow_const 4).mul h).mul t))] with q e l
  have y := z.add l
  rw [add_zero] at y
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ y
  filter_upwards [e,d] with n j i
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (equation_four_cap hs j i.1 i.2.2)
    (abs_nonneg _)).trans_eq (by ring)

theorem sparse_abel :
    ∀ᶠ s : ℝ in atTop,
      BatchSmall (fun q n => finiteAbel s (pinRate q n) n - coeff s n) := by
  filter_upwards [correction_small,bern_sampled] with s a b
  have p : BatchSmall (fun q n => 1/(pinRate q n * V n)) := by
    have h : BatchSmall (fun q n => noise (logRank q n)) := fun _ v => noise_wide v
    refine h.mono (Eventually.of_forall fun q => Eventually.of_forall fun n => ?_)
    rw [pinRate,div_mul_cancel₀ _ (V_pos n).ne',abs_of_nonneg (by positivity)]
    exact noise_ge _
  refine (b.1.sub (a _ (Eventually.of_forall rate_mem) p)).congr fun q n => ?_
  ring

theorem sparse_abel_iff :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, Tendsto (coeff s) atTop (𝓝 K) ↔
      ∀ᶠ q in atTop, Tendsto (fun n => finiteAbel s (pinRate q n) n) atTop (𝓝 K) := by
  filter_upwards [sparse_abel] with s a
  intro K
  constructor
  · intro t
    filter_upwards [a.limit] with q h
    simpa only [sub_add_cancel,zero_add] using h.add t
  intro t
  obtain ⟨q,h,u⟩ := (t.and a.limit).exists
  simpa only [sub_sub_cancel,sub_zero] using h.sub u

end Marks

end PD3
