module

public import PD3.Energy

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

def subSide (t : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in atTop, (t n) ^ d * side n ≤ (side n) ^ d

theorem short_decay {s : ℝ} (hs : 0 < s) {t : ℕ → ℕ} (ht : subSide t) (k p : ℕ) (hk : 0 < k) :
    Tendsto (fun n => (side n:ℝ)^p * ∫ ω, shortEnergy s n (t n) ω ^ k ∂law 3 s)
      atTop (𝓝 0) := by
  obtain ⟨d,_,tgood⟩ := ht
  let b := 3*k+3+p+1
  let r := d*b
  let A := ((2*k+r).factorial:ℝ) * expBound s
  have ap : 0 ≤ A := by unfold A expBound; positivity
  have lim : Tendsto (fun n => A * (1/(side n:ℝ))) atTop (𝓝 0) := by
    simpa using inv_side_limit.const_mul A
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ lim
  · refine mul_nonneg (by positivity) (integral_nonneg fun ω => pow_nonneg ?_ _)
    exact sum_nonneg fun _ _ => energy_nonneg ..
  filter_upwards [tgood] with n hn
  have vp := V_pos n
  have lp := side_pos n
  let L := (side n:ℝ)
  have h : ((t n:ℝ) / L)^d * L ≤ 1 := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos lp _),one_mul]
    dsimp only [L]
    exact_mod_cast hn
  have h' : ((t n:ℝ)/L)^r * L^b ≤ 1 := by
    rw [show r = d*b from rfl,pow_mul,← mul_pow]
    exact pow_le_one₀ (mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) lp.le) _) lp.le) h
  refine (mul_le_mul_of_nonneg_left (short_moment hs n (t n) k r hk)
    (pow_nonneg lp.le _)).trans ?_
  rw [show V n = L^3 by simp [V,L,volumeN]]
  change L ^ p * ((L ^ 3) ^ k * ((t n:ℝ) / L) ^ r *
    ((2*k+r).factorial * (L ^ 3 * expBound s))) ≤ A * (1/L)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ lp]
  refine le_trans ?_ (mul_le_of_le_one_right ap h')
  unfold A b
  rw [pow_add,pow_add,pow_add,pow_mul]
  exact le_of_eq (by ring)

/-- Product of the short contribution with every remaining winding
observable, controlled even when the same history is read repeatedly. -/
theorem mixed_short {s : ℝ} (hs : 0 < s) {t : ℕ → ℕ} (ht : subSide t) (p : ℕ) :
    Tendsto (fun n => (side n:ℝ)^p * ∫ ω, shortEnergy s n (t n) ω * Phi s n ω ∂law 3 s)
      atTop (𝓝 0) := by
  let f n ω := shortEnergy s n (t n) ω * Phi s n ω
  have nn (n : ℕ) (ω : Ω) : 0 ≤ f n ω :=
    mul_nonneg (sum_nonneg fun _ _ => energy_nonneg ..) (Phi_nonneg ..)
  have le (n : ℕ) (ω : Ω) : f n ω ≤ Phi s n ω ^ 2 := by
    rw [_root_.sq]
    exact mul_le_mul_of_nonneg_right (part_le_Phi s n ω (fun C => C.card ≤ t n)) (Phi_nonneg ..)
  have fm (n : ℕ) : Measurable (f n) :=
    (measurable_total s n (fun C => C.card ≤ t n)).mul (measurable_Phi s n)
  have fi (n) : Integrable (f n) (law 3 s) :=
    (Phi_moments hs n 2).mono' (fm n).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (nn ..)]; exact le ..)
  have ss (n) : Integrable (fun ω => shortEnergy s n (t n) ω ^ 2) (law 3 s) :=
    part_moments hs n 2 (fun C => C.card ≤ t n)
  have vv (n) : (∫ ω, Phi s n ω ^ 2 ∂law 3 s) ≤
      V n^2 * ((4:ℕ).factorial * (V n * expBound s)) := by
    have a := peak_moment hs n 0 4
    have q := a.1.const_mul (V n ^ 2)
    refine (integral_mono (Phi_moments hs n 2) q (fun ω => ?_)).trans ?_
    · rw [show 4 = 2*2 from rfl,pow_mul,←mul_pow]
      exact pow_le_pow_left₀ (Phi_nonneg ..) (Phi_bound ..) _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left a.2 (sq_nonneg _)
  let B := ((4:ℕ).factorial:ℝ) * expBound s
  have lim := (short_decay hs ht 2 (p+(p+10)) (by decide)).add (inv_side_limit.const_mul B)
  rw [mul_zero,add_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
    (integral_nonneg (nn n))) (Eventually.of_forall fun n => ?_) lim
  let L := (side n:ℝ)
  have lp : 0 < L := side_pos n
  let z := L^(p+10)
  have zp : 0 < z := pow_pos lp _
  have a := (ss n).const_mul z
  have b := (Phi_moments hs n 2).div_const z
  have c (ω : Ω) : f n ω ≤ z * shortEnergy s n (t n) ω ^ 2 + Phi s n ω ^ 2 / z := by
    have u := nn n ω
    unfold f at u ⊢
    field_simp
    nlinarith only [sq_nonneg (z * shortEnergy s n (t n) ω - Phi s n ω),
      mul_nonneg zp.le u]
  have r := integral_mono (fi n) (a.add b) c
  simp only [Pi.add_apply] at r
  rw [integral_add a b,integral_const_mul,integral_div] at r
  refine (mul_le_mul_of_nonneg_left r (pow_nonneg lp.le p)).trans ?_
  rw [mul_add,← mul_assoc,← pow_add]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (vv n) zp.le) (pow_nonneg lp.le _)).trans_eq ?_)
  rw [show V n = L^3 by simp [V,L,volumeN]]
  change _ = B * (1/L)
  unfold z B
  rw [pow_add]
  field_simp

def longEnergy (s : ℝ) (n t : ℕ) (ω : Ω) : ℝ :=
  ∑ C ∈ (loops s n ω).filter (fun C => ¬ C.card ≤ t), energy s n ω C

theorem energy_split (s : ℝ) (n t : ℕ) (ω : Ω) :
    shortEnergy s n t ω + longEnergy s n t ω = Phi s n ω :=
  sum_filter_add_sum_filter_not _ _ _

theorem first_truncation {s : ℝ} (hs : 0 < s) {t : ℕ → ℕ} (ht : subSide t) :
    Tendsto (fun n => (∫ ω, Phi s n ω ∂law 3 s) -
      ∫ ω, longEnergy s n (t n) ω ∂law 3 s) atTop (𝓝 0) := by
  have a := short_decay hs ht 1 0 (by decide)
  simp only [pow_one,pow_zero,one_mul] at a
  apply a.congr'
  refine Eventually.of_forall fun n => ?_
  have h : Integrable (longEnergy s n (t n)) (law 3 s) := by
    unfold longEnergy
    simpa only [pow_one] using part_moments hs n 1 (fun C => ¬ C.card ≤ t n)
  dsimp only
  rw [← integral_sub (Phi_integrable hs n) h]
  simp_rw [← energy_split s n (t n),add_sub_cancel_right]

theorem second_truncation {s : ℝ} (hs : 0 < s) {t : ℕ → ℕ} (ht : subSide t) :
    Tendsto (fun n => (∫ ω, Phi s n ω ^ 2 ∂law 3 s) -
      ∫ ω, longEnergy s n (t n) ω ^ 2 ∂law 3 s) atTop (𝓝 0) := by
  have a := (mixed_short hs ht 0).const_mul 2
  simp only [pow_zero,one_mul,mul_zero] at a
  have h (n : ℕ) : Integrable (fun ω => longEnergy s n (t n) ω ^ 2) (law 3 s) :=
    part_moments hs n 2 (fun C => ¬ C.card ≤ t n)
  have nn (n : ℕ) (ω : Ω) : 0 ≤ shortEnergy s n (t n) ω :=
    sum_nonneg fun _ _ => energy_nonneg ..
  refine squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr ?_)
    (Eventually.of_forall fun n => ?_) a
  · refine integral_mono (h n) (Phi_moments hs n 2) fun ω => ?_
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => energy_nonneg ..)
      (part_le_Phi s n ω (fun C => ¬ C.card ≤ t n)) _
  have im : Integrable (fun ω => shortEnergy s n (t n) ω * Phi s n ω) (law 3 s) := by
    refine (Phi_moments hs n 2).mono'
      ((measurable_total s n (fun C => C.card ≤ t n)).mul (measurable_Phi s n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nn ..) (Phi_nonneg ..)),_root_.sq]
    exact mul_le_mul_of_nonneg_right (part_le_Phi s n ω (fun C => C.card ≤ t n)) (Phi_nonneg ..)
  rw [← integral_sub (Phi_moments hs n 2) (h n),← integral_const_mul]
  refine integral_mono ((Phi_moments hs n 2).sub (h n)) (im.const_mul 2) (fun ω => ?_)
  dsimp only
  rw [← energy_split s n (t n)]
  nlinarith [sq_nonneg (shortEnergy s n (t n) ω)]

end PD3
