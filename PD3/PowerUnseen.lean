module

public import PD3.PowerMix

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Gap Gap.Wind Pulse Pin TraceArc MarkedCurrent PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s C A H B : ℝ} {n r m k M : ℕ} {R : ℕ → ℕ} {u : ℕ → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {ω : Ω}
  {W : Finset I → ℕ → ℝ}

theorem BatchSmall.of_sq {f : ℕ → ℕ → ℝ}
    (h : BatchSmall (fun q n => f q n^2)) : BatchSmall f := by
  intro u t
  filter_upwards [h _ (t.pow 2)] with q a
  have b := a.sqrt
  simp only [← mul_pow,Real.sqrt_sq_eq_abs,Real.sqrt_zero] at b
  simpa only [tendsto_zero_iff_norm_tendsto_zero,Real.norm_eq_abs,abs_abs] using b

omit [DecidableEq I] in
theorem snap_range (s : ℝ) (n r : ℕ) (ω : Ω) (x : I → Point 3 n) :
    snapped s n ω r x (fun _ => 1) ∈ Set.Icc (0:ℝ) (Phi s n ω) := by
  refine ⟨sum_nonneg fun C _ => ?_,(le_abs_self _).trans (snapped_le _ (by intros; simp))⟩
  split
  · rw [one_mul]; exact energy_nonneg ..
  exact le_rfl

theorem loss_raised {X Y : ℝ} (h : Y ∈ Set.Icc (0:ℝ) X) (d : ℕ) :
    (X^d - Y^d)^2 ≤ (d:ℝ)^2 * X^(2*(d-1)+1) * (X-Y) := by
  have p := h.1
  have b := h.2
  have g := p.trans b
  have z := abs_pow_sub_pow_le X Y d
  rw [abs_of_nonneg (sub_nonneg.mpr b),abs_of_nonneg p,abs_of_nonneg g,max_eq_left b] at z
  have a := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs] at a
  refine a.trans ?_
  have u : (X-Y)^2 ≤ X*(X-Y) := by nlinarith only [mul_nonneg p (sub_nonneg.mpr b)]
  rw [mul_pow,mul_pow,pow_succ X (2*(d-1)),mul_comm 2 (d-1),pow_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u (sq_nonneg (d:ℝ)))
    (sq_nonneg _)).trans_eq (by ring)

variable (I) in
theorem loss_snap (s : ℝ) (n r d : ℕ) (ω : Ω) :
    (Phi s n ω^d - snapPower s n r (I := I) (fun _ _ => 1) d ω)^2 ≤
    (d:ℝ)^2 * Phi s n ω^(2*(d-1)+1) *
      (Phi s n ω - snapAt s n r (I := I) (fun _ _ => 1) ω) := by
  let μ := batch I (Point 3 n)
  let Y (x : I → Point 3 n) := snapped s n ω r x (fun _ => 1)
  have u := Probe.mean_sq μ (fun x => Phi s n ω^d - Y x^d)
  have z := u.trans (μ.mono (fun x => loss_raised (snap_range s n r ω x) d))
  simp only [Law.const_mul,Law.sub,Law.const] at z
  exact z


def snapMean (s : ℝ) (n r m d : ℕ) :=
  ∫ ω, snapPower s n r (I := Fin m) (fun _ _ => 1) d ω ∂law 3 s

def mixMean (s : ℝ) (n r m d : ℕ) :=
  ∫ ω, mixPower s n r (I := Fin m) (fun _ _ => 1) d ω ∂law 3 s

theorem loss_snap_mean (hs : 0 < s) (n r m d : ℕ) :
    ((∫ ω, Phi s n ω^d ∂law 3 s) - snapMean s n r m d)^2 ≤
    ((d:ℝ)^2 * ∫ ω, Phi s n ω^(2*(d-1)+1) ∂law 3 s) * unseen s n r m := by
  let W : Finset (Fin m) → ℕ → ℝ := fun _ _ => 1
  have h : ∀ S k, |W S k| ≤ 1 := by simp [W]
  have y := snap_int hs h n r
  have z := snapPower_int hs h n r d
  have i := (Phi_moments hs n (2*(d-1)+1)).const_mul ((d:ℝ)^2)
  have t := TailEstimate.integrated i ((Phi_integrable hs n).sub y) ((Phi_moments hs n d).sub z)
    (fun _ => mul_nonneg (sq_nonneg _) (pow_nonneg (Phi_nonneg ..) _))
    (fun _ => sub_nonneg.mpr ((le_abs_self _).trans (snap_bound h s n r _)))
    (loss_snap (Fin m) s n r d)
  simp only [Pi.sub_apply,integral_sub (Phi_moments hs n d) z,
    integral_sub (Phi_integrable hs n) y,integral_const_mul] at t
  exact t

theorem snap_tends :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → ∀ d : ℕ,
      BatchSmall (fun q n => (∫ ω, Phi s n ω^d ∂law 3 s) -
        snapMean s n (R n) (logRank q n) d) := by
  filter_upwards [unseen_small,winding_slow,eventually_gt_atTop 0] with s y a hs
  intro k R z d
  apply BatchSmall.of_sq
  refine ((y k R z).mul ((slow_const ((d:ℝ)^2)).mul (a (2*(d-1)+1)))).mono ?_
  filter_upwards with q
  filter_upwards with n
  rw [abs_of_nonneg (sq_nonneg _)]
  exact loss_snap_mean hs n (R n) _ d

theorem power_transfer :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → Reorders s R → ∀ d : ℕ,
      BatchSmall (fun q n => mixMean s n (R n) (logRank q n) d -
        ∫ ω, Phi s n ω^d ∂law 3 s) := by
  filter_upwards [snap_tends,power_mix] with s a b
  intro k R z v d
  have h := BatchSmall.embed (fun q => b k R z v _ (logRank_slow q)
    (fun _ _ _ => 1) (by intros; simp) d)
  exact (h.sub (a k R z d)).congr fun q n => by unfold mixMean snapMean; ring

end Marks

end PD3
