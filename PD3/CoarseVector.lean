module

public import PD3.CoarseRate
public import PD3.VectorLaw
public import PD3.VectorShuffle
public import PD3.PinPolar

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

/-- Use the same readout for the first axis and the sum of the first two axes. -/
def along (c : Bool) (y : R3) := if c then y 0 + y 1 else y 0

def reading (J : Finset I) (c : Bool) (m θ t K : ℝ) : Test I :=
  fun S σ _ y => witness J m θ t K S σ (along c ∘ y)

theorem reading_valid (J : Finset I) (c : Bool) (θ t K : ℝ) (p : 0 ≤ m) :
    let A := witnessRate (Fintype.card I) m θ t K
    Small (reading J c m θ t K) A ∧ Smooth (reading J c m θ t K) (2*A) := by
  constructor
  · intro S σ a y
    exact (probe_valid J θ t K p).1 S σ a (along c ∘ y)
  intro S σ _ y _ v h a b
  rw [mul_comm 2,mul_assoc]
  change |witness J m θ t K S σ (along c ∘ y)-witness J m θ t K S σ (along c ∘ v)| ≤ _
  refine (witness_slope J S σ θ t K p (show 0 ≤ 2*h by positivity) ?_).2.2
  intro i
  have l (d) : |y i d-v i d| ≤ h :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (b i d)
  cases c
  · exact (l 0).trans (by linarith)
  change |y i 0+y i 1-(v i 0+v i 1)| ≤ _
  rw [show y i 0+y i 1-(v i 0+v i 1) = y i 0-v i 0+(y i 1-v i 1) by ring,two_mul]
  exact (abs_add_le ..).trans (add_le_add (l 0) (l 1))

theorem reading_lower (J : Finset I) (c : Bool) (s : ℝ) (n r : ℕ)
    (m θ K : ℝ) (ω : Ω) (p : 0 < t) (l : 10000000*t ≤ 1) :
    -(10000000*t*(1+K^2)) ≤ vectorGap s n r (reading J c m θ t K) ω +
      xRead s n r (reading J c m θ t K) ω := by
  rw [vectorGap,vectorDelta,Law.sub]
  erw [sub_add_cancel]
  refine le_trans (Law.const (batch I (Point 3 n)) _).symm.le (Law.mono _ fun y => ?_)
  exact witness_mean (liveSet s n ω r y) J m θ K (along c ∘ xVector s n ω y) p l

theorem reading_gap (v : VectorReorders s R) (q Q : ℕ) (θ t K : ℝ) :
    ∃ z : ℕ → ℝ, PowerDecay z ∧ ∀ᶠ n in atTop,
      ∀ J : Finset (Fin (logRank Q n)), ∀ c : Bool,
        |∫ ω, vectorGap s n (R n) (reading J c (logRank q n) θ t K) ω ∂law 3 s| ≤ z n := by
  have l := witnessRate_slow (logRank_slow Q) (logRank_slow q) θ t K
  obtain ⟨z,h,g⟩ := v _ _ _ (logRank_slow Q) l ((slow_const 2).mul l)
  refine ⟨z,h,?_⟩
  filter_upwards [g] with n a J c
  have w := witnessRate_nn θ t K (Nat.cast_nonneg (logRank Q n)) (Nat.cast_nonneg (logRank q n))
  have d := reading_valid J c θ t K (Nat.cast_nonneg (logRank q n))
  rw [Fintype.card_fin] at d
  exact a w (mul_nonneg (by norm_num) w) _ (Fintype.card_fin _) _ d.1 d.2

theorem reading_int (J : Finset I) (c : Bool) (s : ℝ) (n r : ℕ)
    (θ t K : ℝ) (p : 0 ≤ m) :
    Integrable (vectorGap s n r (reading J c m θ t K)) (law 3 s) :=
  vectorGap_int (reading_valid J c θ t K p).1 s n r

end Coarse
end Marks

end PD3
