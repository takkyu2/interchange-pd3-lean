module

public import PD3.BandPrice
public import PD3.AbelPhysical

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Pin
open Gap Gap.Wind
set_option synthInstance.maxSize 512
variable {s z : ℝ} {n t a b m M j k : ℕ}

def rootDiscount (k b : ℕ) := ((b:ℝ)⁻¹) ^ ((k:ℝ)⁻¹)

theorem rootDiscount_nn (k b : ℕ) : 0 ≤ rootDiscount k b := by
  unfold rootDiscount; positivity

theorem discount_pow (p : 0 < k) (b : ℕ) :
    rootDiscount k b ^ k = (b:ℝ)⁻¹ :=
  Real.rpow_inv_natCast_pow (by positivity) p.ne'

theorem discount_square (k b : ℕ) :
    rootDiscount k (b^2) = rootDiscount k b ^ 2 := by
  rw [rootDiscount,rootDiscount,Nat.cast_pow,← inv_pow]
  exact (Real.rpow_natCast_mul (by positivity) 2 _).symm.trans
    ((congrArg _ (mul_comm _ _)).trans (Real.rpow_mul_natCast (by positivity) _ 2))

theorem discount_decay (p : 0 < k) : PowerDecay (rootDiscount k) := by
  refine ⟨k*2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3] with b h
  have t : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [abs_of_nonneg (rootDiscount_nn ..),pow_mul,discount_pow p,inv_pow,
    inv_mul_le_iff₀ (by positivity),mul_one,sideR,side]
  have g := Nat.mul_le_mul_left b h
  exact_mod_cast (by rw [pow_two]; omega : b+3 ≤ b^2)

theorem discount_major {f : ℕ → ℝ} (h : PowerDecay f) :
    ∃ k, 0 < k ∧ ∀ᶠ b : ℕ in atTop,
      f b ≤ 2 * (rootDiscount k b - rootDiscount k (b^2)) := by
  obtain ⟨k,p,a⟩ := h
  refine ⟨k,p,?_⟩
  filter_upwards [a,eventually_gt_atTop 0,
    (discount_decay p).limit.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with b v i d
  have y : |f b| ≤ rootDiscount k b := by
    apply le_of_pow_le_pow_left₀ p.ne' (rootDiscount_nn ..)
    rw [discount_pow p,← one_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.le_add_right b 3)) (by positivity)).trans v
  rw [discount_square]
  nlinarith [rootDiscount_nn k b,le_abs_self (f b)]

theorem square_mono_limit {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 z))
    (p : 3 ≤ b) (a : ∀ m ≥ b, f m ≤ f (m^2)) : f b ≤ z := by
  let R := fun n => (fun x : ℕ => x^2)^[n] b
  have e (i : ℕ) : R (i+1) = (R i)^2 := iterate_succ_apply' _ _ _
  have u (i : ℕ) : b+i ≤ R i ∧ f b ≤ f (R i) := by
    induction i with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ i ih =>
      rw [e]
      exact ⟨by have y := at_least_square (b := R i) (by omega); omega,
        ih.2.trans (a _ (by omega))⟩
  have v : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_add_left ..).trans (u i).1) tendsto_id
  exact ge_of_tendsto (h.comp v) (Eventually.of_forall fun i => (u i).2)

theorem late_band :
    ∀ᶠ s : ℝ in atTop, ∃ z : ℕ → ℝ, PowerDecay z ∧
      ∀ᶠ b : ℕ in atTop, ∀ t : ℕ, 2 ≤ t → t ≤ b →
        |latBefore s (b-1) t - rawSecond s t| ≤ (t:ℝ) * z b := by
  filter_upwards [band_decay,eventually_gt_atTop 0] with s h hs
  obtain ⟨v,d,g⟩ := h
  obtain ⟨k,p,a⟩ := discount_major d
  refine ⟨_,(discount_decay p).prod (slow_const 2),?_⟩
  obtain ⟨b₀,h₀⟩ := eventually_atTop.1 (g.and a)
  filter_upwards [eventually_ge_atTop b₀,eventually_ge_atTop 3] with b l q
  intro t r i
  rw [abs_of_nonneg (sub_nonneg.mpr (latBefore_inf hs ..)),sub_le_comm]
  have u := (latBefore_limit hs t).sub ((discount_decay p).limit.const_mul ((t:ℝ)*2))
  rw [mul_zero,sub_zero] at u
  rw [← mul_assoc]
  refine square_mono_limit u q fun m y => ?_
  obtain ⟨c,e⟩ := h₀ m (l.trans y)
  linarith only [c t r (i.trans y),mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) t)]

theorem stopped_raw :
    ∀ᶠ s : ℝ in atTop,
      PowerDecay (fun t => (stoppedSecond s t - rawSecond s t) / t) := by
  filter_upwards [late_band] with s h
  obtain ⟨z,d,w⟩ := h
  refine d.mono ?_
  filter_upwards [w,eventually_ge_atTop 2] with t l p
  rw [abs_div,abs_of_nonneg (a := (t:ℝ)) (Nat.cast_nonneg _),div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < t)),mul_comm]
  exact l t p le_rfl



theorem stopped_iff :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, Physical s K ↔ 0 < K ∧
      Tendsto (fun t => stoppedSecond s t / t) atTop (𝓝 K) := by
  filter_upwards [stopped_raw,eventually_gt_atTop 0] with s v hs
  intro K
  have a := v.limit
  simp only [sub_div] at a
  rw [coefficient_reduction hs]
  constructor
  · rintro ⟨_,p,h⟩
    exact ⟨p,by simpa only [sub_add_cancel,zero_add] using a.add h⟩
  rintro ⟨p,h⟩
  have u : Tendsto (fun t => rawSecond s t / t) atTop (𝓝 K) := by
    simpa only [sub_sub_cancel,sub_zero] using h.sub a
  exact ⟨theta_of_second p u,p,u⟩



end Pin

end PD3
