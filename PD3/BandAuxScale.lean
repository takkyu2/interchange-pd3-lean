module

public import PD3.BandSmear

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

variable {j M : ℕ}

theorem aux_window (h : 16 ≤ T) :
    (T:ℝ)^401 ≤ sideR (aux 401 T) ∧ 16*T ≤ side (aux 401 T) ∧
    (T:ℝ)^800 ≤ V (aux 401 T) := by
  let n := aux 401 T
  have u : 1 ≤ (T:ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have e : sideR n = (T:ℝ)^401 := by
    unfold sideR n
    rw [aux_side (by decide) (by omega),Nat.cast_pow]
  refine ⟨e.ge,?_,?_⟩
  · rw [aux_side (by decide) (by omega)]
    calc
      _ ≤ T^2 := by rw [_root_.sq]; gcongr
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  · change (T:ℝ)^800 ≤ V n
    rw [vol_cube,e,← pow_mul]
    exact pow_le_pow_right₀ u (by decide)

theorem sparse_aux (h : 16 ≤ T) {b : ℕ} (u : (b:ℝ)^800 ≤ T)
    (v : (T:ℝ)^800 ≤ V n) :
    ((diagonal (world n) (b^2)).card:ℝ) / V n ≤ (T:ℝ)^(-400:ℤ) ∧
    (T:ℝ)^400 / V n ∈ Set.Icc (0:ℝ) 1 ∧ (T:ℝ)^400 / V n ≤ (T:ℝ)^(-400:ℤ) := by
  have y : 16 ≤ (T:ℝ) := by exact_mod_cast h
  have z : 1 ≤ (T:ℝ) := by linarith
  have p := V_pos n
  have t : (T:ℝ)^400 / V n ≤ (T:ℝ)^(-400:ℤ) := by
    rw [show (-400:ℤ) = -↑(400:ℕ) from rfl,zpow_neg,zpow_natCast,← one_div,
      div_le_div_iff₀ p (pow_pos (zero_lt_one.trans_le z) _),one_mul,← pow_add]
    exact v
  have i : (b:ℝ)^2 ≤ T := by
    by_cases a : b = 0
    · simp [a]
    exact (pow_le_pow_right₀ (show 1 ≤ (b:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr a)
      (by decide : 2 ≤ (800:ℕ))).trans u
  have c := Nat.cast_le (α := ℝ) |>.mpr (diagonal_size (world n) (b^2))
  push_cast at c
  have j : ((diagonal (world n) (b^2)).card:ℝ) ≤ (T:ℝ)^400 :=
    (show _ ≤ (T:ℝ)^2 by nlinarith only [y,i,c]).trans (pow_le_pow_right₀ z (by decide))
  refine ⟨(div_le_div_of_nonneg_right j p.le).trans t,⟨by positivity,?_⟩,t⟩
  exact div_le_one_of_le₀ ((pow_le_pow_right₀ z (by decide)).trans v) p.le

theorem scaled_error {t v b : ℝ} (u : 1 ≤ b) (l : b ≤ t) (p : 0 ≤ v) :
    2*t^2 * (v * t^(-18:ℤ)) ≤ 2*(v/b) := by
  have q := u.trans l
  have e := zero_lt_one.trans_le q
  rw [show 2*t^2 * (v * t^(-18:ℤ)) = 2*(v*(t^2*t^(-18:ℤ))) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← zpow_natCast,← zpow_add₀ e.ne',div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ p
  have h := zpow_le_zpow_right₀ q (show ((↑(2:ℕ) : ℤ) + -18) ≤ -1 by decide)
  rw [zpow_neg_one] at h
  exact h.trans (by simpa only [one_div] using one_div_le_one_div_of_le (zero_lt_one.trans_le u) l)


theorem shorter_aux :
    ∀ᶠ s : ℝ in atTop, ∀ᶠ T : ℕ in atTop, ∀ k : ℕ,
      ((2:ℝ)^k)^800 ≤ T → (T:ℝ) ≤ ((2:ℝ)^k)^801 →
      ∀ d : Fin 3, localBand d s (aux 401 T) (markCut T) T ≤
        4*(V (aux 401 T)/2^k) := by
  filter_upwards [dyadic_decay,clipping,eventually_gt_atTop 0] with s x y hs
  obtain ⟨q,v⟩ := x
  obtain ⟨r,w⟩ := y
  have e := show 0 < (401:ℕ) by decide
  filter_upwards [w,(aux_top e).eventually v,aux_logs e r,aux_logs e (q*801),
    eventually_ge_atTop 16] with T l c lr lq h
  intro k a b d
  let n := aux 401 T
  let ρ := (T:ℝ)^400/V n
  let W := diagonal (world n) ((2^k)^2)
  have v₀ : ρ*V n = (T:ℝ)^400 := div_mul_cancel₀ _ (V_pos _).ne'
  have j : 0 < T := by omega
  have u : 1 ≤ (T:ℝ) := by exact_mod_cast j
  obtain ⟨r₀,z,f⟩ := aux_window h
  have k₀ : ((↑(2^k:ℕ)):ℝ)^800 ≤ T := by push_cast; exact a
  obtain ⟨fa,pr,lo⟩ := sparse_aux h k₀ f
  rw [pow_mul] at lq
  have yq : logSide n ^ q ≤ (2:ℝ)^k :=
    le_of_pow_le_pow_left₀ (by decide : 801 ≠ 0) (by positivity) (lq.trans b)
  have t : (T:ℝ) ≤ ρ * V n := (le_self_pow₀ u (by decide : 400 ≠ 0)).trans v₀.ge
  have vv := c k T ρ yq a z (a.trans t) pr W (Subset.refl _) d
  have q₀ := l n r₀ ρ pr (lr.trans t) v₀.ge lo W fa d
  have f₀ := (local_le d W hs j z ρ (markCut T)).trans
    (add_le_add (mul_le_mul_of_nonneg_left vv (by norm_num))
      (mul_le_mul_of_nonneg_left q₀ (by positivity)))
  have q₁ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have q₂ := scaled_error q₁ ((le_self_pow₀ q₁ (by decide : 800 ≠ 0)).trans a) (V_pos n).le
  exact f₀.trans ((add_le_add le_rfl q₂).trans_eq (by ring))


end CurrentBand
end Gap

end PD3
