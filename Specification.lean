module

public import PD3.RankEnd
public import PD3.TargetLaw
public import Mathlib.Probability.Moments.Variance

/-!
Specification of the full problem. All symbols below are definitions.
No conjecture is declared as an axiom or as an available theorem.
The integer n indexes physical side n+3 and s precedes all volume limits.
-/

@[expose] public section
noncomputable section
open Classical Finset Function Filter Topology MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction
open Toth34

namespace PD3

def infiniteOrigin (s : ℝ) : Set Ω := {ω | InfiniteAt (lattice s ω) 0}

def latticeDisplacement (s : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ((lattice s ω)^[k] (0 : Loc)) 0

def meanInfinite (s : ℝ) (k : ℕ) : ℝ :=
  (∫ ω in infiniteOrigin s, latticeDisplacement s k ω ∂law 3 s) / theta 3 s

def varInfinite (s : ℝ) (k : ℕ) : ℝ :=
  (∫ ω in infiniteOrigin s, (latticeDisplacement s k ω - meanInfinite s k)^2 ∂law 3 s) /
    theta 3 s

def Physical (s K : ℝ) : Prop :=
  0 < theta 3 s ∧ 0 < K ∧
  (∀ k, IntegrableOn (latticeDisplacement s k) (infiniteOrigin s) (law 3 s) ∧
    IntegrableOn (fun ω => latticeDisplacement s k ω ^ 2) (infiniteOrigin s) (law 3 s)) ∧
  ∃ κ : ℝ, 0 < κ ∧ K = theta 3 s * κ ∧
    Tendsto (fun k => varInfinite s k / k) atTop (𝓝 κ)

def GaussianDescription (K : ℝ) : Prop :=
  ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) → HasSum p 1 →
    IsGaussianProcess (scalarProcess K p) wiener ∧
    (∀ i u d, (∫ w, coordinate K p i u d w ∂wiener) = 0) ∧
    (∀ i j u v d e, covariance (coordinate K p i u d) (coordinate K p j v e) wiener =
      cov K p i j u v d e) ∧
    ∀ w, Tendsto (fun k => ∑ i ∈ range k, bridge K p w i 1) atTop (𝓝 0)

def LimitLaw (K : ℝ) : Prop :=
  IsProbabilityMeasure PD1 ∧ IsProbabilityMeasure wiener ∧ IsProbabilityMeasure target ∧
  Measurable pd ∧
  (∀ᵐ u ∂sticks, (∀ i, 0 ≤ pd u i) ∧ Antitone (pd u) ∧ HasSum (pd u) 1) ∧
  GaussianDescription K ∧
  (∀ θ k, Measurable (limiting θ K k)) ∧
  (∀ᵐ z ∂target, Summable (wSq K z)) ∧
  Integrable (phiInf K) target ∧ Integrable (fun z => phiInf K z ^ 2) target ∧
  (∫ z, phiInf K z ∂target) = K/2 ∧ variance (phiInf K) target = 7*K^2/24

/-- Joint weak convergence of ranked cycle fractions and continuous lifted paths in the uniform topology. -/
def Joint (s K : ℝ) : Prop :=
  ∀ k : ℕ, ∀ φ : Observation k →ᵇ ℝ, Tendsto (fun n => testAt s n k φ) atTop
    (𝓝 (∫ z, φ (limiting (theta 3 s) K k z) ∂target))

def Ranked (s : ℝ) : Prop :=
  ∀ k : ℕ, ∀ φ : (Fin k → ℝ) →ᵇ ℝ,
    Tendsto (fun n => ∫ ω, φ (fun i => share s n ω i.val) ∂law 3 s) atTop
      (𝓝 (∫ u, φ (fun i => theta 3 s * pd u i.val) ∂sticks))

def RankedEnds (s K : ℝ) : Prop :=
  ∀ k : ℕ, ∀ φ : (Fin k → ℝ × R3) →ᵇ ℝ,
    Tendsto (fun n => ∫ ω, φ (fun i =>
      (share s n ω i.val,terminal s n ω i.val)) ∂law 3 s) atTop
      (𝓝 (∫ z, φ (fun i =>
        (theta 3 s * pd z.1 i.val,bridge K (pd z.1) z.2 i.val 1)) ∂target))

def WindingTail (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    (∫ ω, windTail s n k ω ^ 2 ∂law 3 s) < ε

def SquareUI (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n,
    (∫ ω in {ω | R < Phi s n ω}, Phi s n ω ^ 2 ∂law 3 s) < ε

/-- Weak convergence and first two moments of the total winding energy, including rank tails and square uniform integrability. -/
def WindingLimit (s K : ℝ) : Prop :=
  WindingTail s ∧ SquareUI s ∧
  (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ ω, φ (Phi s n ω) ∂law 3 s) atTop
    (𝓝 (∫ z, φ (phiInf K z) ∂target))) ∧
  Tendsto (fun n => ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 (K/2)) ∧
  Tendsto (fun n => variance (Phi s n) (law 3 s)) atTop (𝓝 (7*K^2/24))

def PairLimit (s : ℝ) : Prop := Tendsto (pairProb 3 s) atTop (𝓝 (theta 3 s ^ 2 / 2))

def MassLimit (s : ℝ) : Prop :=
  Tendsto (fun n => Nm s n / V n) atTop (𝓝 (theta 3 s))

def windowFactor (a b : ℝ) : ℝ := (b-a)-(b^2-a^2)/2

def WindowLimit (s K : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    Tendsto (fun n => ∫ ω, window s a b n ω ∂law 3 s) atTop (𝓝 (K*windowFactor a b))

def FiniteWindow (s : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    Tendsto (fun n => (∫ ω, window s a b n ω ∂law 3 s) -
      (2 * ∫ ω, Phi s n ω ∂law 3 s) * windowFactor a b) atTop (𝓝 0)

def Conclusions (s K : ℝ) : Prop :=
  Construction 3 s ∧ Physical s K ∧ LimitLaw K ∧ Joint s K ∧
    WindingLimit s K ∧ PairLimit s ∧ MassLimit s ∧ WindowLimit s K

def StrongTheorem : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ K : ℝ, Conclusions s K

end PD3
