module

public import PD3.FiniteKernel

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

theorem mesh_infinite (hs : 0 < s) {N M : ℕ → ℕ} {H : ℕ → ℝ}
    (v : ∀ᶠ m : ℕ in atTop, (m:ℝ)*logSide m ^ 2 ≤ M m)
    (h : Tendsto (fun m => H m / m) atTop (𝓝 0))
    (a : ∀ᶠ m in atTop, 0 ≤ H m ∧ M m ≤ volumeN (N m) ∧
      ∀ t : ℕ, 0 < t → t ≤ M m → |before s (N m) (t-1) t - stoppedSecond s t| ≤ H m) :
    Tendsto (fun m : ℕ => finiteAbel s (1/m) (N m) - Abel.geometric (stoppedSecond s) m)
      atTop (𝓝 0) := by
  have z := h.add (diagonal_decay (2*jumpExp s) v).power.limit
  rw [zero_add] at z
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [a,eventually_gt_atTop 1] with m y p
  rw [Real.norm_eq_abs]
  exact finite_kernel_compare hs p y.1 y.2.1 y.2.2

theorem mesh_wide (hs : 0 < s) {N : ℕ → ℕ} (c : ∀ᶠ m in atTop, m^8 ≤ N m) :
    Tendsto (fun m : ℕ => finiteAbel s (1/m) (N m) - Abel.geometric (stoppedSecond s) m)
      atTop (𝓝 0) := by
  have v : ∀ᶠ m : ℕ in atTop, (m:ℝ)*logSide m ^ 2 ≤ (↑(m^2:ℕ):ℝ) := by
    filter_upwards [((slow_log.pow 2).add (slow_const 3)).lt_side] with m b
    have e := (le_abs_self _).trans b.le
    simp only [sideR,side,Nat.cast_add,Nat.cast_ofNat] at e
    rw [Nat.cast_pow,pow_two (m:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (52 * jumpExp s)
  refine mesh_infinite hs v h ?_
  filter_upwards [c,eventually_gt_atTop 0] with m p q
  have g : 0 ≤ jumpExp s := (exp_pos _).le
  have y := (Nat.pow_le_pow_right q (by decide : 2 ≤ 8)).trans p
  have e : 0 < N m := (by positivity : 0 < m^8).trans_le p
  refine ⟨by positivity,(y.trans (Nat.le_add_right _ 3)).trans
    (Nat.le_self_pow (by decide : 3 ≠ 0) _),?_⟩
  intro t ht l
  rw [abs_sub_comm]
  refine (lat_torus_compare hs e l ((Nat.sub_le t 1).trans l)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have i : (t:ℝ)^4 ≤ N m := by
    exact_mod_cast (Nat.pow_le_pow_left l 4).trans (by rw [← pow_mul];exact p)
  have j : ((m^2:ℕ):ℝ)^2 ≤ N m := by
    exact_mod_cast (by rw [← pow_mul];exact (Nat.pow_le_pow_right q (by decide : 2*2 ≤ 8)).trans p :
      (m^2)^2 ≤ N m)
  linarith only [mul_le_mul_of_nonneg_right i g,mul_le_mul_of_nonneg_right j g]

theorem diagonal_window {N : ℕ → ℕ} (c : ∀ᶠ m in atTop, m^8 ≤ N m) :
    Tendsto N atTop atTop ∧
      ∀ᶠ m : ℕ in atTop, 1/(m:ℝ) ∈ Set.Ioc 0 1 ∧ sideR (N m) ≤ 1/(m:ℝ) * V (N m) := by
  refine ⟨tendsto_atTop_mono' _ c grow_eight,?_⟩
  filter_upwards [c,eventually_gt_atTop 0] with m p h
  have o : 1 ≤ (m:ℝ) := by exact_mod_cast h
  have w := sideR_ge (N m)
  have u : (m:ℝ) ≤ sideR (N m) := Nat.cast_le.mpr
    ((Nat.le_self_pow (by decide : 8 ≠ 0) _).trans (p.trans (Nat.le_add_right ..)))
  refine ⟨⟨by positivity,(div_le_one (by positivity)).mpr o⟩,?_⟩
  rw [vol_cube,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  have x : 1 ≤ sideR (N m) := by linarith
  rw [show 3 = 2+1 from rfl,pow_succ,mul_comm (sideR (N m)) (m:ℝ)]
  exact mul_le_mul_of_nonneg_right (u.trans (le_self_pow₀ x (by decide))) (sideR_pos _).le

theorem diagonal_compare :
    ∀ᶠ s : ℝ in atTop, ∀ N : ℕ → ℕ, (∀ᶠ m in atTop, m^8 ≤ N m) →
      Tendsto (fun m : ℕ => Pin.mean s (1/m) (N m) 0 - Abel.geometric (rawSecond s) m)
        atTop (𝓝 0) := by
  filter_upwards [diagonal_correction,stopped_abel,eventually_gt_atTop 0] with s a b hs
  intro N c
  obtain ⟨u,e⟩ := diagonal_window c
  have h := ((a N (fun m => 1/m) u e).add (mesh_wide hs c)).add b
  simpa only [sub_add_sub_cancel,zero_add] using h

theorem diagonal_iff :
    ∀ᶠ s : ℝ in atTop, ∀ N : ℕ → ℕ, (∀ᶠ m in atTop, m^8 ≤ N m) → ∀ K : ℝ,
      Physical s K ↔ 0 < K ∧
        Tendsto (fun m : ℕ => Pin.mean s (1/m) (N m) 0) atTop (𝓝 K) := by
  filter_upwards [diagonal_compare,eventually_gt_atTop 0] with s a hs
  intro N c K
  rw [physical_iff_geometric hs]
  apply and_congr_right
  intro _
  constructor
  · intro h
    simpa only [sub_add_cancel,zero_add] using (a N c).add h
  intro h
  simpa only [sub_sub_cancel,sub_zero] using h.sub (a N c)



theorem strong_iff_diagonal :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ, 0 < K ∧ Joint s K ∧
      BernConcentration s K ∧
      Tendsto (fun m : ℕ => Pin.mean s (1/m) (m^8) 0) atTop (𝓝 K) := by
  rw [strong_iff_bern]
  have v : ∀ᶠ m : ℕ in atTop, m^8 ≤ m^8 := Eventually.of_forall fun _ => le_rfl
  constructor
  · intro h
    filter_upwards [h,diagonal_iff] with s t d
    obtain ⟨K,p,j,c⟩ := t
    obtain ⟨q,e⟩ := (d (fun m => m^8) v K).mp p
    exact ⟨K,q,j,c,e⟩
  intro h
  filter_upwards [h,diagonal_iff] with s t d
  obtain ⟨K,p,j,c,e⟩ := t
  exact ⟨K,(d (fun m => m^8) v K).mpr ⟨p,e⟩,j,c⟩



end Pin

end PD3
