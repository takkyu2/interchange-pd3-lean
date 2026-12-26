module

public import PD3.RaiseRemainder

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

/-- Evaluate an arbitrary function of the active incoming data.
The finite permutation and the countable-valued lift encode all these observations. -/
def incoming (s : ℝ) (n r : ℕ) (F : Finset I → (I → ℝ) → ℝ) (ω : Ω) :=
  (batch I (Point 3 n)).E fun x => F (liveSet s n ω r x) (entries s n ω x)

theorem incoming_meas (s : ℝ) (n r : ℕ) (F : Finset I → (I → ℝ) → ℝ) :
    Measurable (incoming s n r F) := measurable_obs s n fun _ ρ g =>
  (batch I (Point 3 n)).E fun x =>
    let S := roster (restrictBox n ρ) x r
    let v := receipt (restrictBox n ρ) x (fun z _ => (g z.val 0:ℝ) / Real.sqrt (V n))
    F S v

def snapPower (s : ℝ) (n r : ℕ) (W : Finset I → ℕ → ℝ) (e : ℕ) (ω : Ω) :=
  (batch I (Point 3 n)).E fun x => (snapped s n ω r x (W (liveSet s n ω r x)))^e

def mixPower (s : ℝ) (n r : ℕ) (W : Finset I → ℕ → ℝ) (e : ℕ) :=
  incoming s n r (fun S y => (shuffle S).E (fun ρ => (moment S (W S) ρ y)^e))

theorem snapPower_bound (h : ∀ S k, |W S k| ≤ 1) (s : ℝ) (n r e : ℕ) (ω : Ω) :
    |snapPower s n r W e ω| ≤ Phi s n ω^e := by
  refine (abs_mean _ ?_).trans_eq (Law.const ..)
  intro x
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (snapped_le x (h _)) _

theorem mixPower_bound (h : ∀ S k, |W S k| ≤ 1) (s : ℝ) (n r e : ℕ) (ω : Ω) :
    |mixPower s n r W e ω| ≤ ((Fintype.card I:ℝ)^2)^e * crest s n ω^e := by
  rw [← mul_pow]
  refine (abs_mean _ ?_).trans_eq (Law.const ..)
  intro x
  refine (abs_mean _ ?_).trans_eq (Law.const ..)
  intro σ
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (entries_moment x σ _ (h _)) _

theorem mixPower_int (hs : 0 < s) (h : ∀ S k, |W S k| ≤ 1) (n r e : ℕ) :
    Integrable (mixPower s n r W e) (law 3 s) :=
  ((crest_integrable hs n e).const_mul (((Fintype.card I:ℝ)^2)^e)).mono'
    (incoming_meas _ _ _ _).aestronglyMeasurable (ae_of_all _ fun ω =>
      by rw [Real.norm_eq_abs]; exact mixPower_bound h s n r e ω)

theorem snapPower_int (hs : 0 < s) (h : ∀ S k, |W S k| ≤ 1) (n r e : ℕ) :
    Integrable (snapPower s n r W e) (law 3 s) := by
  have a : Measurable (snapPower s n r W e) := measurable_obs s n fun cs ρ g =>
    (batch I (Point 3 n)).E fun x =>
      let S := roster (restrictBox n ρ) x r
      let T (C : Finset Loc) := univ.filter fun i => orbitIn (sites 3 n) ρ (x i).val = C
      (∑ C ∈ cs, if r < C.card ∧ (T C).Nonempty then
        W S (T C).card * ((((∑ z ∈ C, g z) 0:ℤ):ℝ)^2 / V n) else 0)^e
  exact (Phi_moments hs n e).mono' a.aestronglyMeasurable (ae_of_all _ fun ω =>
    by rw [Real.norm_eq_abs]; exact snapPower_bound h s n r e ω)

def powerDiff (s : ℝ) (n r : ℕ) (W : Finset I → ℕ → ℝ) (e : ℕ) (ω : Ω) :=
  mixPower s n r W e ω - snapPower s n r W e ω -
    orderGap s n r (raisePay (gridPay W) e) ω

theorem powerDiff_bound (h : ∀ S k, |W S k| ≤ 1) (s : ℝ) (n r e : ℕ) (ω : Ω) :
    |powerDiff s n r W e ω| ≤
      (((Fintype.card I:ℝ)^2)^e * crest s n ω^e + Phi s n ω^e) * failure I s n r ω := by
  rw [powerDiff,mixPower,incoming,snapPower,orderGap,delta,← Law.sub,← Law.sub,
    failure,Law.prob,← Law.const_mul]
  refine abs_mean _ fun x => ?_
  let S := liveSet s n ω r x
  let σ := order (physical s n ω) x
  let f (ρ) := moment S (W S) ρ (entries s n ω x) ^ e
  change |(shuffle S).E f - snapped s n ω r x (W S)^e - ((shuffle S).E f - f σ)| ≤ _
  rw [sub_sub_sub_cancel_left]
  by_cases d : defect (physical s n ω) x r
  · rw [ind_true d,mul_one,← mul_pow]
    refine (abs_sub ..).trans (add_le_add ?_ ?_)
    · unfold f
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (entries_moment x σ S (h _)) _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (snapped_le x (h _)) _
  rw [ind_false d,mul_zero,show f σ = _ from congrArg (· ^ e) (snap_exact d (W S)),sub_self,abs_zero]

end Marks

end PD3
