module

public import PD3.BatchQuad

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
variable {x : I → Point 3 n}

def pinPower (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n d : ℕ) (ω : Ω) :=
  (batch I (Point 3 n)).E fun x => pinnedZ s n ω x ^ d

def livePower (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r d : ℕ) :=
  incoming s n r (I := I) (fun S y => Z S y ^ d)

def sampledPin (s : ℝ) (n m d : ℕ) := ∫ ω, pinPower (Fin m) s n d ω ∂law 3 s

def sampledLive (s : ℝ) (n r m d : ℕ) := ∫ ω, livePower (Fin m) s n r d ω ∂law 3 s

variable (I) in
theorem pinPower_int (hs : 0 < s) (n d : ℕ) : Integrable (pinPower I s n d) (law 3 s) := by
  have a : Measurable (pinPower I s n d) := by
    unfold pinPower
    simp only [pinnedZ,Pin.fixed_quad]
    exact measurable_obs s n fun _ ρ g =>
      (batch I (Point 3 n)).E fun x =>
        (arcSquares (restrictBox n ρ) (pins x) (fun y => (g y.val 0:ℝ)) / V n)^d
  refine ((crest_integrable hs n d).const_mul ((Fintype.card I:ℝ)^d)).mono'
    a.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,← mul_pow]
  refine (abs_mean _ ?_).trans_eq (Law.const ..)
  intro x
  obtain ⟨p,b⟩ := pinnedZ_range s n ω x
  rw [abs_pow,abs_of_nonneg p]
  exact pow_le_pow_left₀ p b d

variable (I) in
theorem livePower_int (hs : 0 < s) (n r d : ℕ) :
    Integrable (livePower I s n r d) (law 3 s) := by
  refine ((crest_integrable hs n d).const_mul ((Fintype.card I:ℝ)^d)).mono'
    (incoming_meas _ _ _ _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,← mul_pow]
  refine (abs_mean _ ?_).trans_eq (Law.const ..)
  intro x
  obtain ⟨p,b⟩ := Z_range (liveSet s n ω r x) s n ω x
  rw [abs_pow,abs_of_nonneg p]
  exact pow_le_pow_left₀ p b d

theorem interval_power {X Y H : ℝ} (a : X ∈ Set.Icc 0 H) (b : Y ∈ Set.Icc 0 H)
    (d : ℕ) :
    (X^(d+1)-Y^(d+1))^2 ≤ ((d:ℝ)+1)^2 * H^(2*d+1) * |X-Y| := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  have g := p.trans h
  have u : |X-Y| ≤ H := abs_le.mpr ⟨by linarith,by linarith⟩
  have x := abs_pow_sub_pow_le X Y (d+1)
  rw [Nat.add_sub_cancel,abs_of_nonneg p,abs_of_nonneg q,Nat.cast_add,Nat.cast_one] at x
  have y := x.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (p.trans (le_max_left X Y)) (max_le h k) d) (by positivity))
  have z := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs] at z
  refine z.trans ?_
  rw [mul_pow,mul_pow,pow_succ H (2*d),mul_comm 2 d,pow_mul]
  have t : |X-Y|^2 ≤ H*|X-Y| := by rw [pow_two]; gcongr
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (sq_nonneg _))
    (sq_nonneg _)).trans_eq (by ring)


def debitPin (I : Type) [Fintype I] [DecidableEq I] (s : ℝ) (n r : ℕ) (ω : Ω) :=
  shortCrest s n r ω + crest s n ω * failure I s n r ω

variable (I) in
theorem pin_step (s : ℝ) (n r d : ℕ) (ω : Ω) :
    (pinPower I s n (d+1) ω - livePower I s n r (d+1) ω)^2 ≤
      ((((d:ℝ)+1)^2 * (Fintype.card I:ℝ)^(2*d+1) * (Fintype.card I:ℝ)) *
        crest s n ω^(2*d+1)) * debitPin I s n r ω := by
  let μ := batch I (Point 3 n)
  let X (x : I → Point 3 n) := pinnedZ s n ω x
  let Y (x : I → Point 3 n) := Z (liveSet s n ω r x) (entries s n ω x)
  have h := Probe.mean_sq μ (fun x => X x^(d+1)-Y x^(d+1))
  have b (x : I → Point 3 n) := interval_power (pinnedZ_range s n ω x)
    (Z_range (liveSet s n ω r x) s n ω x) d
  have c := crest_nn s n ω
  have t := h.trans (μ.mono (fun x => (b x).trans
    (mul_le_mul_of_nonneg_left (pin_difference s n r ω x) (by positivity))))
  simp only [Law.sub,Law.const_mul,Law.add,Law.const] at t
  refine t.trans_eq ?_
  rw [debitPin,failure,Law.prob,mul_pow (Fintype.card I:ℝ)]
  unfold μ
  ring

end Marks

end PD3
