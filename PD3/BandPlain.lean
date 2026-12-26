module

public import PD3.BandPick
public import PD3.ConductMean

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

open Real
variable {ε : ℝ}

theorem crude_mean (hs : 0 < s) (j : 0 < T) (z : 16*T ≤ side n)
    (ρ : ℝ) (W : Finset (Point 3 n)) :
    average d W s ρ T ≤ ((T:ℝ)^2 * (4 * clockMom s 2)) * V n := by
  refine (Law.mono (chooseSet (Point 3 n) ρ)
    (f := fun P => ∫ ω, total d s (W ∪ P) T ω ∂law 3 s)
    (g := fun _ => ∫ ω, faceCost d s n T ω ∂law 3 s)
    (fun P => integral_mono (total_int d (W ∪ P) hs j) (face_int d hs n T).1
      (fun ω => coarse_band d j z s ω _))).trans ?_
  rw [Law.const]
  exact (face_int d hs n T).2.trans_eq (by ring)

theorem last_top : Tendsto lastLevel atTop atTop := by
  refine tendsto_atTop.2 fun J => ?_
  filter_upwards [last_end,eventually_gt_atTop (32*2^J)] with n h a
  by_contra! t
  have g := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) t.le
  unfold side at h
  have y := h.2
  omega

theorem pure_sum :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, ∃ (q : ℕ) (B : ℝ), 0 < B ∧
      ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, ∀ ρ : ℝ,
      logSide n^q ≤ ρ*V n → ρ ∈ Set.Icc 0 1 → ρ^r*sideR n ≤ 1 →
      ∀ d : Fin 3, (∑ i ∈ range (lastLevel n+1),
        (i+1:ℝ)^k * average d (∅ : Finset (Point 3 n)) s ρ (2^i)) ≤ B*V n := by

  filter_upwards [pure_tails,eventually_gt_atTop 0] with s a hs
  intro k
  obtain ⟨q,v⟩ := a k
  obtain ⟨J,h⟩ := (v 1 zero_lt_one).exists
  let u (i : ℕ) := (i+1:ℝ)^k * (((2^i:ℕ):ℝ)^2*(4*clockMom s 2))
  have l : 0 ≤ ∑ i ∈ range J, u i := sum_nonneg fun i _ => by unfold u clockMom; positivity
  refine ⟨q,(∑ i ∈ range J, u i) + 1,by positivity,?_⟩
  intro r hr
  filter_upwards [h r hr,last_end,last_top.eventually (eventually_ge_atTop J)] with n b z w
  intro ρ p t e d
  rw [← sum_range_add_sum_Ico _ (w.trans (Nat.le_succ _)),add_mul,sum_mul]
  apply add_le_add _ (b ρ p t e d)
  refine sum_le_sum fun i hi => ?_
  have m := (mem_range.mp hi).le.trans w
  have j := le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) m)) z.1
  unfold u
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (crude_mean d hs (by positivity) j ρ ∅) (by positivity)


theorem low_density (q : ℕ) :
    ∀ᶠ n in atTop, Marks.pinRate q n ^ 1 * sideR n ≤ 1 := by
  filter_upwards [(Marks.logRank_slow q).lt_side] with n h
  have w : 1 ≤ sideR n := by linarith [sideR_ge n]
  rw [pow_one,Marks.pinRate,div_mul_eq_mul_div,div_le_one (V_pos n),vol_cube]
  refine le_trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h.le)
    (sideR_pos n).le) ?_
  rw [← _root_.sq]
  exact pow_le_pow_right₀ w (by decide)

theorem wide_density : ∀ᶠ m : ℕ in atTop, (1/(m:ℝ))^9 * sideR (m^8) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 3] with m h
  have a : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,div_le_one (by positivity)]
  have p : 3 ≤ m^8 := h.trans (Nat.le_self_pow (by decide) m)
  show ((side (m^8):ℕ):ℝ) ≤ (m:ℝ)^9
  exact_mod_cast (show side (m^8) ≤ m^9 by
    unfold side
    rw [show 9 = 8+1 from rfl,pow_succ m 8]
    have t := Nat.mul_le_mul_left (m^8) h
    omega)

theorem both_tails :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, ∀ᶠ q in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
      (∀ᶠ n in atTop, ∀ d : Fin 3,
        (∑ i ∈ Ico J (lastLevel n+1), (i+1:ℝ)^k *
          average d (∅ : Finset (Point 3 n)) s (Marks.pinRate q n) (2^i)) ≤ ε*V n) ∧
      (∀ᶠ m : ℕ in atTop, ∀ d : Fin 3,
        (∑ i ∈ Ico J (lastLevel (m^8)+1), (i+1:ℝ)^k *
          average d (∅ : Finset (Point 3 (m^8))) s (1/m) (2^i)) ≤ ε*V (m^8)) := by

  filter_upwards [pure_tails] with s f
  intro k
  obtain ⟨i,u⟩ := f k
  filter_upwards [Marks.logRank_large (slow_log.pow i)] with q t
  intro ε e
  filter_upwards [u ε e] with J b
  constructor
  · filter_upwards [t,Marks.rate_mem q,low_density q,b 1 (by decide)] with n a p h z
    exact z _ (by rw [Marks.pinRate,div_mul_cancel₀ _ (V_pos n).ne']; exact a)
      ⟨p.1.le,p.2⟩ h
  obtain ⟨c,w⟩ := Pin.diagonal_window (N := fun m => m^8) (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [w,wide_density,c.eventually (slow_log.pow i).lt_side,
    c.eventually (b 9 (by decide))] with m y h a z
  exact z _ ((le_abs_self _).trans (a.le.trans y.2)) ⟨y.1.1.le,y.1.2⟩ h


end CurrentBand
end Gap

end PD3
