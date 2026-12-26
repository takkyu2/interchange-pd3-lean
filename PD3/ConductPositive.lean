module

public import PD3.ConductMesh
public import PD3.InitialRates
public import PD3.Tune

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace Conduct
open Slots Current MeshLift Canopy Wind
set_option synthInstance.maxSize 512
variable {n m B J j k r i : ℕ} {s q t p d M : ℝ}

theorem pick_rates (hs : 0 < s) (ht : 2 ≤ t) :
    ∃ p d : ℝ, 0 < p ∧ p ≤ 1/2 ∧ 0 < d ∧ 4*d ≤ s ∧ 16*d ≤ (localRate t ^2)^12 ∧
      Real.exp (-(32*s/p)/2)+8*Real.exp (-(d/p)/2) ≤ (localRate t ^2)^12 := by
  let a := (localRate t ^2)^12
  have ta : 0 < a := by
    have : 0 < t := by linarith
    unfold a localRate
    positivity
  let d := min (s/4) (a/16)
  let p := min (1/2) (d*a/18)
  have u : 0 < d := by unfold d; positivity
  have v : 0 < p := by unfold p; positivity
  have l : d ≤ s/4 := min_le_left ..
  have z : d ≤ a/16 := min_le_right ..
  have w : p ≤ d*a/18 := min_le_right ..
  refine ⟨p,d,v,min_le_left ..,u,by linarith,show 16*d ≤ a by linarith,?_⟩
  have h : Real.exp (-(d/p)/2) ≤ a/9 := by
    rw [neg_div,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 9)]
    have e : 9 ≤ a*(d/p/2) := by
      field_simp
      linarith
    rw [one_mul]
    exact e.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) ta.le)
  have h' : Real.exp (-(32*s/p)/2) ≤ Real.exp (-(d/p)/2) := by
    rw [Real.exp_le_exp]
    gcongr
    linarith
  change _ ≤ a
  linarith

theorem price_small {δ : ℝ} (hs : 1 ≤ s) (cost : Costs B r t s δ) :
    priceFactor B * (16:ℝ)^3 * ((1/t)^90)^6 ≤ 1/2 := by
  have h : (16:ℝ) ≤ (B^r:ℕ) := by linarith [cost.2.2.2.1]
  refine le_trans ?_ cost.2.2.2.2.1
  have : 0 < t := by linarith [cost.1]
  gcongr

theorem flux_positive :
    ∀ᶠ s : ℝ in atTop, ∃ (b : ℝ) (f : ℕ → ℝ), 0 < b ∧ Polylog f ∧
      ∀ᶠ n in atTop, ∀ r : ℝ, f n ≤ r*V n → r ≤ 1 → b ≤ markedFlux s r n := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have e : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  have z : 8^111 ≤ B := le_max_right ..
  filter_upwards [Gap.adapt e a z,eventually_ge_atTop 1] with s h u
  obtain ⟨A,t,δ,hs,dt,cost⟩ := h
  have sp := lt_of_lt_of_le zero_lt_one u
  obtain ⟨p,d,hp,c,hd,ds,tiny,low⟩ := pick_rates sp cost.1
  have w := rapid_depth (j := testLevel) B 16 1 (Eventually.of_forall tests_lower)
  refine ⟨floorRate B (32*s/p) p / 2,_,half_pos (floor_pos _ (by positivity) hp),cap_small A.a,?_⟩
  filter_upwards [level_ok e A.a,eventually_ge_atTop (B^A.n),offset_fits e A.a 3,
    w.power.limit.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n g l j risk
  intro r b m
  unfold Wind.offset at j
  have y := flux_lower g.1 A g.2 dt cost.1 (l.trans (Nat.le_add_right n 3)) hs
    (by omega : testLevel n + 6 ≤ level B n) (price_small u cost) risk hp c hd ds tiny low b
    (mul_le_of_le_one_left (V_pos n).le m)
  rwa [mul_div_cancel_right₀ _ (V_pos n).ne'] at y

end Conduct
end Gap

end PD3
