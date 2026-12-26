module

public import PD3.SimpleMoment

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open Real
variable {s : ℝ} {n t : ℕ}

def liveStep (s : ℝ) (t : ℕ) := {ω : Ω | Long (lattice s ω) 0 (t-1)}

theorem liveStep_meas (s : ℝ) (t : ℕ) : MeasurableSet (liveStep s t) := by
  exact measurable_long (measurable_lattice s) 0 (t-1)

def stoppedSecond (s : ℝ) (t : ℕ) := ∫ ω in liveStep s t, latX s t 0 ω ^ 2 ∂law 3 s

theorem lat_fourth (hs : 0 < s) (t : ℕ) :
    (∫ ω, latX s t 0 ω ^ 4 ∂law 3 s) ≤ (t:ℝ)^4 * (24*jumpExp s) := by
  apply le_of_tendsto_of_tendsto (latX_power_limit hs t 4 0) tendsto_const_nhds
  refine Eventually.of_forall fun n => ?_
  have a := travel_moments hs n t 4 (by decide)
  refine (integral_mono (boxX_int hs n t 4 0) a.1 ?_).trans (by
    simpa [Nat.factorial] using a.2)
  intro ω
  change boxX s n t 0 ω ^ 4 ≤ _
  rw [← (abs_of_nonneg (by positivity : (0:ℝ) ≤ boxX s n t 0 ω ^ 4)),abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((coord_radius ..).trans
    (Nat.cast_le.mpr (radius_S s n t ω))) _

theorem raw_le_stopped (hs : 0 < s) (t : ℕ) : rawSecond s t ≤ stoppedSecond s t := by
  have e : infiniteOrigin s ⊆ liveStep s t := fun _ b j _ => b j
  exact setIntegral_mono_set (latX_int hs t 2 0).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall e)

theorem stopped_compare (s : ℝ) (t : ℕ) (hn : 0 < n) (ω : Ω) :
    (liveStep s t).indicator (fun ω => latX s t 0 ω ^ 2) ω ≤
      (surviving s n (t-1)).indicator (fun ω => boxX s n t 0 ω ^ 2) ω +
        (latX s t 0 ω ^ 4 + (travel s n t ω:ℝ)^2) / n := by
  have p : 0 ≤ (surviving s n (t-1)).indicator (fun ω => boxX s n t 0 ω ^ 2) ω :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  by_cases y : ω ∈ liveStep s t
  · rw [Set.indicator_of_mem y]
    by_cases z : 2 * travel s n t ω ≤ n
    · have h : ω ∈ surviving s n (t-1) := (coupled_long
        ((Nat.mul_le_mul_left 2 (travel_mono s n ω (Nat.sub_le t 1))).trans z)).mpr y
      rw [Set.indicator_of_mem h,boxX,(confined z).2]
      exact le_add_of_nonneg_right (by positivity)
    apply le_add_of_nonneg_of_le p
    rw [le_div_iff₀ (by positivity)]
    have e : (n:ℝ) ≤ 2 * travel s n t ω := by exact_mod_cast (Nat.le_of_not_ge z)
    linarith only [sq_nonneg (latX s t 0 ω^2 - (travel s n t ω:ℝ)),
      mul_le_mul_of_nonneg_left e (sq_nonneg (latX s t 0 ω))]
  rw [Set.indicator_of_notMem y]
  exact add_nonneg p (by positivity)


theorem stopped_bound (hs : 0 < s) (t : ℕ) (hn : 0 < n) :
    stoppedSecond s t ≤ before s n (t-1) t +
      ((t:ℝ)^4 * (24*jumpExp s) + (t:ℝ)^2 * (2*jumpExp s))/n := by
  obtain ⟨m,k⟩ := travel_moments hs n t 2 (by decide)
  let l := latX_int hs t 4 0
  let a := (boxX_int hs n t 2 0).indicator (surviving_meas s n (t-1))
  have y := integral_mono ((latX_int hs t 2 0).indicator (liveStep_meas s t))
    (a.add ((l.add m).div_const n)) (stopped_compare s t hn)
  rw [integral_add' a ((l.add m).div_const n),integral_div,integral_add' l m,
    integral_indicator (liveStep_meas s t),integral_indicator (surviving_meas s n (t-1))] at y
  refine y.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add (lat_fourth hs t) ?_) (Nat.cast_nonneg _)))
  simpa [Nat.factorial] using k

def wide (t : ℕ) := (t+3)^4

theorem wide_top : Tendsto wide atTop atTop :=
  tendsto_atTop_mono (fun t => (Nat.le_add_right t 3).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) (t+3))) tendsto_id

theorem wide_price (hs : 0 < s) (t : ℕ) :
    stoppedSecond s t ≤ before s (wide t) (t-1) t + 26 * jumpExp s := by
  have p : 0 < wide t := by unfold wide; positivity
  have one : 1 ≤ (t:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have a : (t:ℝ)^4 ≤ wide t := by unfold wide; push_cast; gcongr; linarith
  have b : (t:ℝ)^2 ≤ wide t := by
    unfold wide
    push_cast
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (t:ℝ) ≤ t+3) 2).trans
      (pow_le_pow_right₀ one (by decide))
  refine (stopped_bound hs t p).trans (add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr ?_))
  have w : 0 ≤ jumpExp s := (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right a w,mul_le_mul_of_nonneg_right b w]

end Pin

end PD3
