module

public import PD3.BandRisk
public import PD3.RoamScale

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3


open Toth34.Route Toth34.Grid
namespace Gap
namespace CurrentBand
open Slots MeshLift Current Current.PeriodFlow Conduct
set_option synthInstance.maxSize 512
variable {s : ℝ} {n m T : ℕ} (d : Fin 3)

open Probe Current.Resol Real
variable {a x y z v ε γ K : ℝ} {i j h : ℤ} {A H O r : ℕ}

open Canopy Wind
variable {B k J : ℕ} {δ u : ℝ}

open Probe.Layout
variable {ρ : ℝ}

set_option maxHeartbeats 650000 in
/-- The auxiliary deterministic set need only contain the indicated line.
The density is any real in [0,1] above the stated volume threshold. -/
theorem dyadic_decay :
    ∀ᶠ s : ℝ in atTop, ∃ q : ℕ, ∀ᶠ n in atTop, ∀ (k T : ℕ) (ρ : ℝ),
      logSide n ^ q ≤ (2:ℝ)^k →
      ((2:ℝ)^k)^800 ≤ T → 16*T ≤ side n →
      ((2:ℝ)^k)^800 ≤ ρ*V n → ρ ∈ Set.Icc 0 1 →
      ∀ W : Finset (Point 3 n), Gap.diagonal (world n) ((2^k)^2) ⊆ W →
      ∀ d : Fin 3, average d W s ρ T ≤ V n / 2^k := by
  let B := max (max 100000 (81^4*320^2)) (8^111)
  have b : 100000 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have a : Ample B := (le_max_right ..).trans (le_max_left ..)
  filter_upwards [Gap.adapt b a (le_max_right ..),eventually_ge_atTop 1] with s o z
  obtain ⟨P,u,δ,hs,dt,cost⟩ := o
  have h : 0 < s := zero_lt_one.trans_le z
  have sz : 16 ≤ B^P.n := by
    have e : (16:ℝ) ≤ (↑(B^P.n:ℕ):ℝ) := by linarith only [z,cost.2.2.2.1]
    exact_mod_cast e
  have hd := cost.2.1
  obtain ⟨q,th⟩ := thresholds B P.n h P.a
  refine ⟨q,?_⟩
  filter_upwards [eventually_ge_atTop 3,level_ok b P.a,tune_large b P.a h sz,th,
    tiny rapid_threshold,tiny (rapid_threshold.right (mod_volume.pow 2)),
    tiny (rapid_depth B (B^P.n) ((u^104)^2)),tiny (rapid_invalid h hd),
    tiny (rapid_risk B P.n h hd)] with n n₀ g tune ht y y' f j w
  intro k T ρ l t d₀ hp pr W line d
  let x : ℝ := 2^k
  obtain ⟨x₀,l₁,l₂,l₃,l₄,l₅,l₆,l₇⟩ := ht x l
  have xp : 1000 ≤ x := (le_abs_self _).trans x₀
  have r : 1 ≤ x := le_trans (by norm_num) xp
  have xx := le_self_pow₀ r (show 2 ≠ 0 by decide)
  have h₀ := xp.trans xx
  have eq : (base (k*2):ℝ) = x^2 := by simp [base,x,pow_mul]
  have e : base (k*2) = (2^k)^2 := pow_mul 2 k 2
  rw [← e] at line
  have t₀ : (x^2)^400 ≤ T := by rw [← pow_mul]; exact t
  have p₀ : (x^2)^400 ≤ ρ*V n := by rw [← pow_mul]; exact hp
  have r₀ : x^2 ≤ sideR n := by
    exact ((le_self_pow₀ (r.trans xx) (show 400 ≠ 0 by decide)).trans t₀).trans
      (Nat.cast_le.mpr (by omega))
  have c : 2 ≤ x^2 := le_trans (by norm_num) h₀
  have m (v : ℝ) (hl : |v| ≤ x) := (le_abs_self _).trans (hl.trans xx)
  have k₁ : Size (x^2) (32*s/thinning n) 1 := ⟨c,by rw [zpow_one]; exact l₅.trans xx⟩
  have k₂ : Size (x^2) (anchorLoss B (Wind.offset P.n (testLevel n)) (B^P.n)
      (spanRadius B P.n n) (fineLevel n) (32*s/thinning n) (thinning n)) 1 :=
    ⟨c,by rw [zpow_one]; exact l₆.trans xx⟩
  refine (scale_estimate d n₀ g.1 P g.2 dt cost hs tune eq t₀ d₀ p₀ pr W line h₀
    (m _ l₁) (m _ l₂) (m _ l₃) (m _ l₄) k₁ k₂ (y _ h₀ r₀) (y' _ h₀ r₀)
    (f _ h₀ r₀) (j _ h₀ r₀) (w _ h₀ r₀)).trans ?_
  have pos := zero_lt_one.trans_le r
  calc
    _ ≤ x * V n / x^2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans l₇) (V_pos n).le) (by positivity)
    _ = V n / x := by field_simp

end CurrentBand
end Gap

end PD3
