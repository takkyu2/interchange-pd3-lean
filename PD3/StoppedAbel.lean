module

public import PD3.BandSum
public import PD3.SparseAbel

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open Gap Gap.Wind
set_option synthInstance.maxSize 512
variable {s z : ℝ} {n t a b m M j k : ℕ}

theorem stopped_le (hs : 0 < s) (t : ℕ) :
    stoppedSecond s t ≤ (t:ℝ)^2 * (2*jumpExp s) := by
  refine (setIntegral_le_integral (latX_int hs t 2 0)
    (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
  apply le_of_tendsto_of_tendsto (latX_power_limit hs t 2 0) tendsto_const_nhds
  refine Eventually.of_forall fun n => ?_
  have a := travel_moments hs n t 2 (by decide)
  refine (integral_mono (boxX_int hs n t 2 0) a.1 ?_).trans (by
    simpa [Nat.factorial] using a.2)
  intro ω
  change boxX s n t 0 ω ^ 2 ≤ _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((coord_radius ..).trans
    (Nat.cast_le.mpr (radius_S s n t ω))) _

theorem series_shift {v : ℕ → ℝ} {C : ℝ}
    (a : ∀ t, 0 ≤ v t) (e : ∀ t, v t ≤ (t:ℝ)^2 * C)
    (p : 1 < m) : Summable (fun j : ℕ => v (j+1) * Abel.mesh m ^ j) := by
  obtain ⟨i,h⟩ := Abel.mesh_mem p
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (a _) (pow_nonneg i.le _))
    ?_ (geometrically_summable ⟨i,h⟩ C)
  intro j
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (e _) (pow_nonneg i.le _)

theorem stopped_abel :
    ∀ᶠ s : ℝ in atTop,
    Tendsto (fun m => Abel.geometric (stoppedSecond s) m -
        Abel.geometric (rawSecond s) m) atTop (𝓝 0) := by
  filter_upwards [stopped_raw,eventually_gt_atTop 0] with s d hs
  let f := fun j : ℕ => stoppedSecond s (j+1) - rawSecond s (j+1)
  have u : Tendsto (fun j : ℕ => f j / j) atTop (𝓝 0) := by
    have a := (d.limit.comp (tendsto_add_atTop_nat 1)).mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1)
    rw [zero_mul] at a
    refine a.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j p
    simp only [comp_apply,f,Nat.cast_add,Nat.cast_one]
    field_simp
  refine ((Abel.converse u).comp Abel.mesh_limit).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with m p
  have b := series_shift (v := stoppedSecond s) (fun _ =>
    integral_nonneg fun _ => sq_nonneg _) (stopped_le hs) p
  have c := series_shift (raw_nonneg s) (raw_ballistic hs) p
  simp only [comp_apply,abel,Abel.geometric,f,sub_mul,
    show 1 - Abel.mesh m = 1/(m:ℝ) by unfold Abel.mesh; ring]
  rw [b.tsum_sub c,mul_sub]

theorem stopped_abel_iff :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, Physical s K ↔
      0 < K ∧ Tendsto (Abel.geometric (stoppedSecond s)) atTop (𝓝 K) := by
  filter_upwards [stopped_abel,eventually_gt_atTop 0] with s a hs
  intro K
  rw [physical_iff_geometric hs]
  apply and_congr_right
  intro _
  constructor
  · intro h
    simpa only [sub_add_cancel,zero_add] using a.add h
  intro h
  simpa only [sub_sub_cancel,sub_zero] using h.sub a

end Pin

end PD3
