module

public import PD3.QuietDelta

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

namespace Marks
open Gap Gap.Wind PD3.Dyadic
set_option synthInstance.maxSize 512
variable {s d C A η Q : ℝ} {n r m k M : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] {y : I → Point 3 n} {ω : Ω}

variable (I) in
theorem quiet_sample (p : 0 < A) (h : |d| ≤ 1/8) (z : 0 < C)
    (s : ℝ) (n r : ℕ) (ω : Ω) :
    snapAt s n r (byCard (I := I) (lineWeight d)) ω +
      orderGap s n r (quietPay (I := I) d C) ω ≤
      (4*(Fintype.card I:ℝ)^2/C^2)*crest s n ω^2 + rent s n ω / A +
      A^3*(Phi s n ω - snapAt s n r (I := I) (fun _ _ => 1) ω) +
      mismatch (Fintype.card I) A C * failure I s n r ω := by
  have a := (batch I (Point 3 n)).mono (quiet_price p h z s n r ω)
  rw [Law.add,Law.add,Law.add,Law.const,Law.const_mul,Law.const_mul,Law.sub,Law.const] at a
  exact a

theorem rent_int (hs : 0 < s) (n : ℕ) : Integrable (rent s n) (law 3 s) :=
  (((integrable_const (1:ℝ)).add (Phi_moments hs n 2)).const_mul _).add (windCount_int ..)

variable (I) in
theorem quiet_mean (hs : 0 < s) (p : 0 < A) (h : |d| ≤ 1/8) (z : 0 < C)
    (n r : ℕ) :
    (∫ ω, snapAt s n r (byCard (I := I) (lineWeight d)) ω ∂law 3 s) +
      (∫ ω, orderGap s n r (quietPay (I := I) d C) ω ∂law 3 s) ≤
      (4*(Fintype.card I:ℝ)^2/C^2) * (∫ ω, crest s n ω^2 ∂law 3 s) +
      (∫ ω, rent s n ω ∂law 3 s) / A +
      A^3*((∫ ω, Phi s n ω ∂law 3 s) -
        (∫ ω, snapAt s n r (I := I) (fun _ _ => 1) ω ∂law 3 s)) +
      mismatch (Fintype.card I) A C * (∫ ω, failure I s n r ω ∂law 3 s) := by
  have a := snap_int hs (W := byCard (I := I) (lineWeight d)) (fun S => line_bound h S.card) n r
  have b := orderGap_int (quiet_bounded (I := I) h z.le) s n r
  have c := (crest_integrable hs n 2).const_mul (4*(Fintype.card I:ℝ)^2/C^2)
  have f := (rent_int hs n).div_const A
  have g := (Phi_integrable hs n).sub (snap_int hs
    (W := fun (_ : Finset I) _ => 1) (by intros; simp) n r)
  have i := g.const_mul (A^3)
  have j := (failure_int I s n r).const_mul (mismatch (Fintype.card I) A C)
  erw [← integral_add a b,← integral_const_mul,← integral_div,
    ← integral_sub (Phi_integrable hs n) (snap_int hs (W := fun (_ : Finset I) _ => 1)
      (by intros; simp) n r),← integral_const_mul,← integral_const_mul,
    ← integral_add c f,← integral_add (c.add f) i,← integral_add ((c.add f).add i) j]
  exact integral_mono (a.add b) (((c.add f).add i).add j) (quiet_sample I p h z s n r)

theorem rent_small :
    ∀ᶠ s : ℝ in atTop, Polylog (fun n => ∫ ω, rent s n ω ∂law 3 s) := by
  filter_upwards [winding_slow,winding_count_slow,eventually_gt_atTop 0] with s u h hs
  refine (((slow_const 3).mul ((slow_const 1).add (u 2))).add h).mono ?_
  filter_upwards with n
  have pos (ω) : 0 ≤ rent s n ω := add_nonneg
    (mul_nonneg (by norm_num) (add_nonneg zero_le_one (sq_nonneg _))) (windCount_bounds ..).1
  rw [abs_of_nonneg (integral_nonneg pos)]
  unfold rent
  erw [integral_add (((integrable_const (1:ℝ)).add (Phi_moments hs n 2)).const_mul _)
    (windCount_int ..),integral_const_mul,integral_add (integrable_const _) (Phi_moments hs n 2)]
  simp

theorem unseen_mean (hs : 0 < s) (p : 0 < η) (o : η ≤ Nm s n / V n)
    (q : 0 < Q) (v : r ≤ M) (z : V n / Q < M+1) (b : 0 < m) :
    (∫ ω, Phi s n ω ∂law 3 s) -
      (∫ ω, snapAt s n r (I := Fin m) (fun _ _ => 1) ω ∂law 3 s) ≤
      (∫ ω, shortEnergy s n M ω ∂law 3 s) +
      chargeRate Q 6 η * (∫ ω, debit (Fin m) s n r ω ∂law 3 s) := by
  have : Nonempty (Fin m) := ⟨⟨0,b⟩⟩
  have h : GridUpper (fun _ => 1) (fun _ _ => 1) η 6 0 := by
    refine ⟨by intros; simp,by intros; simp,?_⟩
    intro k j _ _ x _
    rw [add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have g := weighted_mean (Fin m) hs p o (by norm_num) q v z le_rfl h
  simp only [weighted,one_mul,zero_mul,add_zero] at g
  rw [show byCard (I := Fin m) (fun _ _ => 1) = fun _ _ => (1:ℝ) from rfl] at g
  unfold Phi
  linarith only [g]


theorem quiet_inequality (hs : 0 < s) (p : 0 < η) (o : η ≤ Nm s n / V n)
    (h : |d| ≤ 1 / envelope η) (a : 0 < A) (c : 0 < C) (q : 0 < Q)
    (v : r ≤ M) (z : V n / Q < M+1) (b : 0 < m) :
    d * tiltCost s n ≤
      (4*(m:ℝ)^2/C^2)*(∫ ω, crest s n ω^2 ∂law 3 s) + (∫ ω, rent s n ω ∂law 3 s)/A +
      (1+A^3)*((∫ ω, shortEnergy s n M ω ∂law 3 s) +
        chargeRate Q 6 η * (∫ ω, debit (Fin m) s n r ω ∂law 3 s)) +
      mismatch m A C * (∫ ω, failure (Fin m) s n r ω ∂law 3 s) -
      (∫ ω, orderGap s n r (quietPay (I := Fin m) d C) ω ∂law 3 s) := by
  have : Nonempty (Fin m) := ⟨⟨0,b⟩⟩
  have l := weighted_mean (Fin m) hs p o (by norm_num) q v z le_rfl (slope_upper p h)
  have e := slope_mean hs n d
  unfold expected at e
  rw [e,zero_mul,add_zero] at l
  have h₁ := h.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8)
    (by linarith only [envelope_ge p]))
  have u := quiet_mean (Fin m) hs a h₁ c n r
  rw [Fintype.card_fin] at u
  linarith only [l,u,mul_le_mul_of_nonneg_left (unseen_mean hs p o q v z b)
    (pow_nonneg a.le 3)]


end Marks

end PD3
