module

public import PD3.BernPower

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

def bernMoment (s p : ℝ) (n d : ℕ) :=
  (chooseSet (Point 3 n) p).E (costPower s n d)

def pinRate (q n : ℕ) := (logRank q n:ℝ)/V n

theorem costPower_swap {Y : Type} [Fintype Y] (hs : 0 < s) (μ : Law Y)
    (f : Y → Finset (Point 3 n)) (d : ℕ) :
    μ.E (fun y => costPower s n d (f y)) =
      ∫ ω, μ.E (fun y => costAt s n (f y) ω ^ d) ∂law 3 s := by
  simp only [Law.E,costPower]
  rw [integral_finsetSum _ (fun y _ => (costAt_int hs n d (f y)).const_mul (μ.mass y))]
  simp only [integral_const_mul]

theorem bern_mean (hs : 0 < s) (p : ℝ) (n : ℕ) : bernMoment s p n 1 = Pin.mean s p n 0 := by
  simpa only [id_eq,pow_one] using! costPower_swap hs (chooseSet (Point 3 n) p) id 1

theorem batch_moment (hs : 0 < s) (n m d : ℕ) :
    (batch (Fin m) (Point 3 n)).E (fun x => costPower s n d (pins x)) = sampledPin s n m d :=
  costPower_swap hs _ _ d

theorem rate_small (q : ℕ) : PowerDecay (pinRate q) := by
  unfold pinRate
  simpa only [one_mul,div_eq_mul_inv] using volume_small.prod (logRank_slow q)

theorem rate_mem (q : ℕ) : ∀ᶠ n in atTop, pinRate q n ∈ Set.Ioc 0 1 := by
  filter_upwards [logRank_pos q,(rate_small q).limit.eventually (ge_mem_nhds zero_lt_one)]
    with n h a
  exact ⟨div_pos (Nat.cast_pos.mpr h) (V_pos n),a⟩

theorem compare_small :
    BatchSmall (fun q n => noise (logRank q n) + (logRank q n:ℝ)^2/V n) := by
  apply BatchSmall.add (fun _ t => noise_wide t)
  refine BatchSmall.embed fun q => LogNegligible.power ?_
  simpa only [one_mul,div_eq_mul_inv] using volume_small.prod ((logRank_slow q).pow 2)

theorem bern_batch :
    ∀ᶠ s : ℝ in atTop, ∀ d : ℕ, BatchSmall (fun q n =>
      bernMoment s (pinRate q n) n (d+1) - sampledPin s n (logRank q n) (d+1)) := by
  filter_upwards [costPower_uniform,eventually_gt_atTop 0] with s b hs
  intro d
  obtain ⟨k,u⟩ := b d
  refine (compare_small.mul ((slow_const 2).mul ((slow_const (eraseRate d)).mul
    (slow_log.pow k)))).mono (Eventually.of_forall fun q => ?_)
  filter_upwards [u,logRank_pos q,rate_mem q] with n l p w
  have h := (div_le_one (V_pos n)).mp w.2
  rw [← batch_moment hs,bernMoment,pinRate,← vol_eq n]
  rw [← vol_eq n] at h
  exact compare_pins p h l.1 l.2

theorem bern_sampled :
    ∀ᶠ s : ℝ in atTop,
      BatchSmall (fun q n => Pin.mean s (pinRate q n) n 0 - coeff s n) ∧
      BatchSmall (fun q n =>
        24 * windingMoment s 2 n - 13 * bernMoment s (pinRate q n) n 2) := by
  filter_upwards [bern_batch,pin_sampled,eventually_gt_atTop 0] with s h k hs
  constructor
  · refine ((h 0).add k.1).congr fun q n => ?_
    rw [sub_add_sub_cancel,bern_mean hs]
  refine (k.2.sub ((h 1).mul (slow_const 13))).congr fun q n => ?_
  norm_num
  ring



end Marks

end PD3
