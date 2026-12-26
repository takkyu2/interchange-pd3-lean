module

public import PD3.CoarseRecover
public import PD3.EntryCoefficient

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory
open Toth34 Toth34.Readers Toth34.Torus
namespace PD3

open Toth34.Route Current Splice Two
namespace Marks
open Equiv Equiv.Perm
namespace Coarse

set_option synthInstance.maxSize 512
variable {I : Type} [Fintype I] [DecidableEq I]
  {S B U : Finset I} {i j a b x y : I} {π σ : Perm I}
  {p q e : ℝ}

variable {D J : Finset I} {M t z m K θ : ℝ} {f : I → ℝ}

open Gap Gap.Wind Pin Pulse TraceArc MarkedCurrent PD3.Dyadic VectorOrder
variable {s ρ : ℝ} {n r k Q q₀ : ℕ} {R : ℕ → ℕ} {ω : Ω}
  {P : Finset (Point 3 n)} {x : I → Point 3 n} {c : Bool}

variable {L : ℝ}

theorem lower_daily (J : Finset I) (c : Bool) (θ K : ℝ)
    (u : 0 ≤ m) (p : 0 < L) (a : 0 < t) (l : 10000000*t ≤ 1)
    (s : ℝ) (n r : ℕ) (ω : Ω) :
    -(10000000*t*(1+K^2)) ≤ vectorGap s n r (reading J c m θ t K) ω +
      ((batch I (Point 3 n)).E (fun x => protectedTest s n r c m θ t K L (J.image x) ω) +
      (witnessRate (Fintype.card I) m θ t K+L)*failure I s n r ω +
      (L*width J^6)*allowanceAt I s n r ω) := by
  refine (reading_lower J c s n r m θ K ω a l).trans (add_le_add le_rfl ?_)
  refine (Law.mono _ (recover_test J c θ t K u p s n r ω)).trans ?_
  rw [Law.add,Law.add,Law.const_mul,Law.const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (allowance_dominates I s n r c ω)
    (mul_nonneg p.le (pow_nonneg (width_pos J).le _)))

def price (s : ℝ) (n r : ℕ) (c : Bool) (m θ t K L : ℝ) (P : Finset (Point 3 n)) :=
  ∫ ω, protectedTest s n r c m θ t K L P ω ∂law 3 s

theorem lower_batch {M : ℕ} (J : Finset (Fin M)) (hs : 0 < s)
    (u : 0 ≤ m) (p : 0 < L) (a : 0 < t) (l : 10000000*t ≤ 1)
    (h : ∀ P, Integrable (protectedTest s n r c m θ t K L P) (law 3 s)) :
    -(10000000*t*(1+K^2)) ≤
      (∫ ω, vectorGap s n r (reading J c m θ t K) ω ∂law 3 s) +
      ((batch (Fin M) (Point 3 n)).E (fun x => price s n r c m θ t K L (J.image x)) +
      (witnessRate M m θ t K+L)*(∫ ω, failure (Fin M) s n r ω ∂law 3 s) +
      (L*width J^6)*(4*(markTotal s n r M+highMean s n r M))) := by
  have d := lower_daily J c θ K u p a l s n r
  rw [Fintype.card_fin] at d
  have j := reading_int J c s n r θ t K u
  obtain ⟨k,b⟩ := average_integral (batch (Fin M) (Point 3 n)) (fun y => h (J.image y))
  have y := (failure_int (Fin M) s n r).const_mul (witnessRate M m θ t K+L)
  have f := (allowance_integral hs n r M).1.const_mul (L*width J^6)
  have e := integral_mono (integrable_const _) (j.add ((k.add y).add f)) d
  rw [integral_const,probReal_univ,one_smul,integral_add' j ((k.add y).add f),
    integral_add' (k.add y) f,integral_add' k y,b,integral_const_mul,integral_const_mul,
    (allowance_integral hs n r M).2] at e
  exact e

def penalty (s : ℝ) (n r M : ℕ) (m θ t K L z : ℝ) :=
  z + (witnessRate M m θ t K+L)*(∫ ω, failure (Fin M) s n r ω ∂law 3 s) +
    (L*(4*m+1)^6)*(4*(markTotal s n r M+highMean s n r M))

theorem lower_uniform {M : ℕ} (J : Finset (Fin M)) (hs : 0 < s)
    (u : 0 ≤ m) (p : 0 < L) (a : 0 < t) (l : 10000000*t ≤ 1)
    (h : ∀ P, Integrable (protectedTest s n r c m θ t K L P) (law 3 s))
    (v : |∫ ω, vectorGap s n r (reading J c m θ t K) ω ∂law 3 s| ≤ z)
    (w : (J.card:ℝ) ≤ 4*m) :
    -(10000000*t*(1+K^2)) ≤
      (batch (Fin M) (Point 3 n)).E (fun x => price s n r c m θ t K L (J.image x)) +
      penalty s n r M m θ t K L z := by
  have b := lower_batch J hs u p a l h
  have k : 0 ≤ 4*(markTotal s n r M+highMean s n r M) := by
    rw [← (allowance_integral hs n r M).2]
    exact integral_nonneg (fun _ => allowance_nn ..)
  have d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (width_pos J).le
      (show width J ≤ 4*m+1 from add_le_add w le_rfl) 6) p.le) k
  unfold penalty
  linarith only [b,d,(le_abs_self _).trans v]

theorem penalty_limit :
    ∀ᶠ s : ℝ in atTop, ∀ k R, admissible k R → VectorReorders s R →
    ∀ q : ℕ, ∀ θ t K : ℝ, ∀ L : ℕ → ℝ, Polylog L → ∀ᶠ Q in atTop,
      ∀ z, PowerDecay z → Tendsto (fun n => penalty s n (R n) (logRank Q n)
        (logRank q n) θ t K (L n) (z n)) atTop (𝓝 0) := by
  filter_upwards [failure_decay,high_small,Marks.total_small,snap_of_reorders] with s d h u a
  intro k R v r q θ t K L j
  have l := (u k R v (a k R v r.first)).add (h R)
  have w := j.mul ((((slow_const 4).mul (logRank_slow q)).add (slow_const 1)).pow 6)
  filter_upwards [((l.mul (slow_const 4)).mul w).limit] with Q b
  intro z x
  have e := (d k R v _ (logRank_slow Q)).prod
    ((witnessRate_slow (logRank_slow Q) (logRank_slow q) θ t K).add j)
  simpa only [penalty,zero_add] using (x.add e).limit.add b

end Coarse
end Marks

end PD3
