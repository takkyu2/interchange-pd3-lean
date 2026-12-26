module

public import PD3.BandPairing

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

open Wind
variable {k i l r J : ℕ} {ρ x y : ℝ}

theorem local_current :
    ∀ᶠ s : ℝ in atTop, ∃ q : ℕ, ∀ᶠ T : ℕ in atTop, ∀ k : ℕ,
      ((2:ℝ)^k)^800 ≤ T → (T:ℝ) ≤ ((2:ℝ)^k)^801 →
      ∀ n : ℕ, (T:ℝ)^401 ≤ sideR n →
      ∀ ρ : ℝ, ρ ∈ Set.Icc 0 1 → logSide n ^ q ≤ ρ*V n → (T:ℝ)^400 ≤ ρ*V n →
      ρ ≤ (T:ℝ)^(-400:ℤ) →
      ∀ W : Finset (Point 3 n), (W.card:ℝ)/V n ≤ (T:ℝ)^(-400:ℤ) →
      ∀ d : Fin 3, average d W s ρ T ≤ 14*(V n/2^k) := by
  filter_upwards [clip_decay,clipping,eventually_gt_atTop 0] with s c v hs
  obtain ⟨q,h⟩ := v
  refine ⟨q,?_⟩
  filter_upwards [c,h,eventually_ge_atTop 1000] with T f g l
  intro k u y n a ρ p q₀ x t W w d
  have b : 16*T ≤ side n := by
    have m := (cut_range (A := T) (by exact_mod_cast l) a).1
    have i := le_self_pow₀ (show 1 ≤ T by omega) (show 400 ≠ 0 by decide)
    omega
  have z := g n a ρ p q₀ x t W w d
  have h₁ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have e := scaled_error h₁ ((le_self_pow₀ h₁ (by decide : 800 ≠ 0)).trans u) (V_pos n).le
  have v₀ := (average_le d W hs (by omega : 0 < T) b ρ (markCut T)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (f k u y n a d) (by norm_num))
      ((mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*(T:ℝ)^2)).trans e))
  exact v₀.trans_eq (by ring)

theorem diag_le (n : ℕ) (h : k ≤ l) :
    diagonal (world n) ((2^k)^2) ⊆ diagonal (world n) ((2^l)^2) := by
  unfold diagonal
  apply image_mono
  apply range_mono
  gcongr


theorem small_size (j : 0 < T) (v : (T:ℝ)^401 ≤ sideR n)
    (f : ((T:ℝ)^400)^r ≤ sideR n) (hr : 0 < r) (p : 0 ≤ ρ)
    (h : ρ^r * sideR n ≤ 1) (W : Finset (Point 3 n)) (b : W.card ≤ side n) :
    ρ ≤ (T:ℝ)^(-400:ℤ) ∧ (W.card:ℝ)/V n ≤ (T:ℝ)^(-400:ℤ) := by
  have u : 1 ≤ (T:ℝ) := by exact_mod_cast j
  have c := sideR_pos n
  have t := (pow_le_pow_right₀ u (show 400 ≤ (401:ℕ) by decide)).trans v
  have e : (W.card:ℝ) ≤ sideR n := Nat.cast_le.mpr b
  rw [show (-400:ℤ) = -↑(400:ℕ) from rfl,zpow_neg,zpow_natCast,← one_div]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_pow_le_pow_left₀ hr.ne' zero_le_one
    rw [mul_pow,one_pow]
    exact (mul_le_mul_of_nonneg_left f (pow_nonneg p _)).trans h
  rw [div_le_div_iff₀ (V_pos n) (by positivity),one_mul,vol_cube]
  exact (mul_le_mul e t (by positivity) c.le).trans
    (by rw [← _root_.sq]; exact pow_le_pow_right₀ (by linarith [sideR_ge n]) (by decide))

theorem small_fit (k r : ℕ) :
    ∀ᶠ n in atTop, ∀ T : ℕ, (T:ℝ) ≤ (logSide n^k)^801 →
      (T:ℝ)^401 ≤ sideR n ∧ ((T:ℝ)^400)^r ≤ sideR n := by
  have h := (slow_log.pow k).pow 801
  filter_upwards [(h.pow 401).lt_side,((h.pow 400).pow r).lt_side] with n u v
  intro T z
  refine ⟨(pow_le_pow_left₀ (Nat.cast_nonneg _) z _).trans ((le_abs_self _).trans u.le),?_⟩
  exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) z _) r).trans
    ((le_abs_self _).trans v.le)



/-- A single set of pins works at all sufficiently large widths. -/
theorem all_scales :
    ∀ᶠ s : ℝ in atTop, ∃ q J : ℕ, ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop,
    ∀ (l : ℕ) (ρ : ℝ), logSide n^q ≤ (2:ℝ)^l → ((2:ℝ)^l)^800 ≤ ρ*V n →
      ρ ∈ Set.Icc 0 1 → ρ^r*sideR n ≤ 1 →
      ∀ W : Finset (Point 3 n), diagonal (world n) ((2^l)^2) ⊆ W → W.card ≤ side n →
      ∀ k T : ℕ, J ≤ T → ((2:ℝ)^k)^800 ≤ T → (T:ℝ) ≤ ((2:ℝ)^k)^801 →
      16*T ≤ side n → ∀ d : Fin 3, average d W s ρ T ≤ 14*(V n/2^(min k l)) := by
  filter_upwards [dyadic_decay,local_current] with s f g
  obtain ⟨i,y⟩ := f
  obtain ⟨j,z⟩ := g
  obtain ⟨J,w⟩ := eventually_atTop.1 z
  let q := i + j + i*801*400
  refine ⟨q,J,?_⟩
  intro r h
  filter_upwards [y,small_fit i r,logSide_top.eventually (eventually_ge_atTop 1)]
    with n v a b
  intro l ρ u p pr hp W d₀ c k T k₀ t m t₀ d
  have ii : logSide n ^ i ≤ (2:ℝ)^l := (pow_le_pow_right₀ b
    (show i ≤ q by unfold q; omega)).trans u
  have z₂ : (1:ℝ) ≤ 2 := by norm_num
  have pivot := pow_le_pow_right₀ z₂ (min_le_right k l)
  by_cases e : logSide n^i ≤ (2:ℝ)^k
  · have step := (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ z₂ (min_le_left k l))
      800).trans t
    have pd := (pow_le_pow_left₀ (by positivity) pivot 800).trans p
    refine (v (min k l) T ρ ?_ step t₀ pd pr W ((diag_le n (min_le_right ..)).trans d₀) d).trans
      (le_mul_of_one_le_left (div_nonneg (V_pos n).le (by positivity)) (by norm_num))
    rcases min_choice k l with q|q <;> rw [q] <;> assumption
  have y₀ := (not_le.mp e).le
  have x := m.trans (pow_le_pow_left₀ (by positivity) y₀ _)
  obtain ⟨h₁,h₂⟩ := a T x
  have i₀ := (one_le_pow₀ (one_le_pow₀ z₂)).trans t
  have jp : 0 < T := by exact_mod_cast i₀
  obtain ⟨p₁,p₂⟩ := small_size jp h₁ h₂ h pr.1 hp W c
  have q₀ := u.trans ((le_self_pow₀ (one_le_pow₀ z₂) (show 800 ≠ 0 by decide)).trans p)
  have y₁ := (pow_le_pow_right₀ b (show j ≤ q by unfold q; omega)).trans q₀
  have y₂ := (pow_le_pow_right₀ b (show i*801*400 ≤ q by unfold q; omega)).trans q₀
  rw [pow_mul,pow_mul] at y₂
  rw [min_eq_left ((pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (y₀.trans ii))]
  exact w T k₀ k t m n h₁ ρ pr y₁ ((pow_le_pow_left₀ (Nat.cast_nonneg _) x _).trans y₂)
    p₁ W p₂ d


end CurrentBand
end Gap

end PD3
