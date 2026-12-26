module

public import PD3.MatchPhase

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Gap.Sync

open Toth34.Route Toth34.Grid Conduct Slots MeshLift Current Current.PeriodFlow
set_option synthInstance.maxSize 512
variable {n m t : ℕ} {s p ρ : ℝ} {o : draw n s m}

open Pool CurrentBand Wind
variable {q e M U : ℕ} {ε : ℝ}

theorem density_small (e : ℕ) (u : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, ρ^e * sideR n ≤ 1 → ρ ≤ ε := by
  filter_upwards [sideR_top.eventually (eventually_gt_atTop (1/ε^e))] with n h
  intro ρ g
  by_contra! w
  exact (not_lt.mpr g) (((div_lt_iff₀ (pow_pos u e)).mp h).trans_le
    (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u.le w.le e)
        (sideR_pos n).le))

theorem weaker {Q : ℕ} (h : Region e q n ρ) (w : 1 ≤ logSide n) (g : Q ≤ q) :
    Region e Q n ρ :=
  ⟨h.1,(pow_le_pow_right₀ w g).trans h.2.1,h.2.2⟩

theorem mass_large (h : Region e q n ρ) (w : 1 ≤ logSide n) (g : 1 ≤ q) :
    logSide n ≤ ρ * V n := by
  simpa only [pow_one] using (weaker h w g).2.1

theorem predict_eventual (hs : 0 < s) (hp : 0 < p) (z : p ≤ 1) (h : ρ ∈ Set.Icc 0 1)
    (c : M ≤ U) (v : residual s ρ n M U + ρ * M < ε) :
    ∀ᶠ m in atTop,
      (rooted (lot n s ρ p m)).prob (fun x => ¬Predict M x) ≤ ε := by
  have y := ((gap_limit ∅ ((world n).proj 0) s ρ M U).add_const (ρ*M)).eventually (ge_mem_nhds v)
  filter_upwards [y,(limit_size s).eventually (ge_mem_nhds hp)] with m w g
  obtain ⟨a,b,_⟩ := mesh_bounds (tor n) hs m (le_trans g z)
  exact (predict_prob h c hs hp z a.le (b.trans g)).trans w

theorem inverse_small (u : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, (A:ℝ)^(-69:ℤ) ≤ ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/ε)),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with A h g
  change (A:ℝ)^(-(69:ℕ):ℤ) ≤ ε
  rw [zpow_neg,zpow_natCast,← one_div,div_le_iff₀ (pow_pos (by linarith : 0 < (A:ℝ)) _)]
  rw [div_le_iff₀ u,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ g (by decide)) u.le)

theorem prediction :
    ∀ᶠ s : ℝ in atTop, ∃ Q : ℕ, ∀ q ≥ Q, ∀ p : ℝ, 0 < p → p ≤ 1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ A : ℕ in atTop, ∀ e : ℕ, ∀ᶠ n in atTop, ∀ ρ, Region e q n ρ →
    ∀ᶠ m in atTop, (rooted (lot n s ρ p m)).prob (fun x => ¬Predict (markCut A) x) ≤ ε := by
  filter_upwards [small_residual,eventually_gt_atTop 0] with s y hs
  obtain ⟨k,u⟩ := y
  refine ⟨k+1,?_⟩
  intro q a p hp z ε b
  filter_upwards [u,inverse_small (show 0 < ε/3 by positivity)] with A h a₁
  intro e
  filter_upwards [sideR_top.eventually (eventually_ge_atTop ((A:ℝ)^401)),
    logSide_top.eventually (eventually_ge_atTop ((A:ℝ)^400)),
    logSide_top.eventually (eventually_ge_atTop 1),
    density_small e (by positivity : 0 < (ε/3)/(markCut A + 1))] with n g g' w v
  intro ρ d
  obtain ⟨U,c,u₁⟩ := h n g ρ d.1.1.le (weaker d w (show k ≤ q by omega)).2.1
    (g'.trans (mass_large d w (by omega)))
  refine predict_eventual hs hp z ⟨d.1.1.le,d.1.2⟩ c ?_
  have r := (le_div_iff₀ (by positivity : (0:ℝ) < markCut A + 1)).mp (v ρ d.2.2)
  linarith only [u₁.trans a₁,r,d.1.1,b]

end Gap.Sync

end PD3
