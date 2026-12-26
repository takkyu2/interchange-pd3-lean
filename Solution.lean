module

public import Specification
public import PD3.ArcCover
public import PD3.PinPhysical
public import PD3.Passage
public import PD3.FreshEnergy
public import PD3.ArcSaving
public import PD3.WindingSaving
public import PD3.LatticeSlow
public import PD3.PhysicalDiagonal
public import PD3.EmpiricalLaw
public import PD3.PermFourth
public import PD3.BridgePositive
public import PD3.AxisClosure
public import PD3.EndpointDetection
public import PD3.PathShuffle
public import PD3.PathClosure
public import PD3.PinTwo
public import PD3.ConductResults
public import PD3.ResolAxis
public import PD3.ResolUnbias
public import PD3.BandPhysical
public import PD3.BandDecay
public import PD3.BandPlain
public import PD3.PortPair
public import PD3.PortDiffusive
public import PD3.PoolProfile
public import PD3.MatchSelect
public import PD3.MatchPhysical
public import PD3.PricePoisson
public import PD3.CoarseVariance
public import PD3.SkewClosure
public import PD3.JointFinal
public import PD3.JointConditional
public import PD3.LatticeConditional
public import PD3.PinnedConclusion
public import PD3.ShortMoments
public import PD3.PalomarStatement

/-!
Public results for three-dimensional Poisson random interchange.
The goal in Specification.lean is distinguished from the theorems proved here.
-/

public section
open Filter Topology MeasureTheory Toth34 Toth34.Torus
namespace PD3

/-- Convergence of the ranked lengths in the actual clock process.
The threshold is simultaneous in every fixed number of ranks. -/
theorem three_dimensional_ranked :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      Construction 3 s ∧ 0 < theta 3 s ∧ Ranked s ∧
      PairLimit s ∧ MassLimit s ∧ NoMiddle s := ranked_and_mass

/-- Construction, covariance and moments of the candidate limiting law. -/
theorem ranked_bridge_law {K : ℝ} (hK : 0 ≤ K) : LimitLaw K := limit_law hK

/-- Finite-volume and infinite-volume assertions with no diffusion assumption. -/
theorem displacement_estimates {s : ℝ} (hs : 0 < s) :
    (∀ k, IntegrableOn (latticeDisplacement s k) (infiniteOrigin s) (law 3 s) ∧
      IntegrableOn (fun ω => latticeDisplacement s k ω ^ 2) (infiniteOrigin s) (law 3 s) ∧
      meanInfinite s k = 0 ∧ rawSecond s k ≤ k^2 * (2*s)) ∧
    (∀ n k, Integrable (fun ω => Phi s n ω ^ k) (law 3 s)) ∧
    ∀ t : ℕ → ℕ, subSide t → ∀ k p : ℕ, 0 < k →
      Tendsto (fun n => (side n:ℝ)^p * ∫ ω, shortEnergy s n (t n) ω ^ k ∂law 3 s)
        atTop (𝓝 0) :=
  ⟨fun k => ⟨(physical_integrability hs k).1,(physical_integrability hs k).2,
    mean_zero hs k,raw_ballistic hs k⟩,Phi_moments hs,fun _ ht => short_decay hs ht⟩

/-- This theorem is conditional on the joint limit with endpoints and an
upper bound on the second moment of the total winding energy. -/
theorem from_endpoints {s K : ℝ} (hs : 0 < s) (hθ : 0 < theta 3 s) (hK : 0 ≤ K)
    (h : RankedEnds s K) (u : MomentUpper s (13*K^2/24) 2) :
    PairLimit s ∧ MassLimit s ∧ WindingLimit s K ∧ WindowLimit s K ∧ FiniteWindow s :=
  h.consequences hs hθ hK u

/-- Equivalent characterization of `StrongTheorem` via iterated pin averages, joint path convergence, and a second-moment upper bound. -/
theorem reduction :
    StrongTheorem ↔ ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, 0 < K ∧ Pin.iterated s K Nat.sqrt ∧
        Joint s K ∧ MomentUpper s (13*K^2/24) 2 := Pin.strong_iff_pins

/-- The joint threshold for ranks, total mass and the finite-volume
normalization of every fixed window. The upper and lower endpoints may
even coincide for the estimate with logarithmic weights. -/
theorem three_dimensional_ranked_windows :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      Construction 3 s ∧ 0 < theta 3 s ∧ Ranked s ∧ PairLimit s ∧
      MassLimit s ∧ NoMiddle s ∧ FiniteWindow s ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → ∀ r : ℕ,
        Tendsto (fun n => Gap.Wind.logSide n ^ r *
          ((∫ ω, window s a b n ω ∂law 3 s) -
            (2 * ∫ ω, Phi s n ω ∂law 3 s) * windowFactor a b)) atTop (𝓝 0) := by
  obtain ⟨u,p,h⟩ := ranked_and_mass
  obtain ⟨v,g⟩ := eventually_atTop.1 ((finite_window_all.and Marks.window_negligible).and
    (eventually_ge_atTop u))
  refine ⟨v,p.trans_le (g _ le_rfl).2,fun s hs => ?_⟩
  obtain ⟨⟨a,d⟩,e⟩ := g s hs
  obtain ⟨c,t,y,l,m,k⟩ := h s e
  exact ⟨c,t,y,l,m,k,a,fun i j x w z r => d i j x w z _ (Gap.Wind.slow_log.pow r)⟩

/-- A positive limiting coefficient is not needed for this equivalence. -/
theorem window_iff_coefficient :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, WindowLimit s K ↔
      Tendsto (fun n => 2 * ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 K) := window_iff

open Gap.Wind in
theorem winding_estimates :
    ∀ᶠ s : ℝ in atTop,
      Polylog (fun n => ∫ ω, windCount s n ω ∂law 3 s) ∧
      Polylog (fun t => varInfinite s t / t) ∧
      (∀ j : ℕ, Polylog (fun n => ∫ ω, Phi s n ω ^ j ∂law 3 s)) ∧
      (∀ e r : ℕ, ∃ ℓ : ℕ, ∀ K : ℕ → ℕ,
        (∀ᶠ n in atTop, logSide n^ℓ ≤ K n + 1) →
        Tendsto (fun n => logSide n^r * ∫ ω, windTail s n (K n) ω ^ (e+1) ∂law 3 s)
          atTop (𝓝 0)) ∧
      ∀ e r : ℕ, ∃ ℓ : ℕ, ∀ M : ℕ → ℕ,
        (∀ᶠ n in atTop, M n * logSide n^ℓ ≤ V n) →
        Tendsto (fun n => logSide n^r *
          ∫ ω, Dyadic.shortCrest s n (M n) ω ^ (e+1) ∂law 3 s) atTop (𝓝 0) :=
  winding_count_slow.and (Pin.conditional_slow.and (Marks.winding_slow.and
    (rank_winding_moments_log.and Dyadic.short_crest_log)))

open Marks ProbabilityTheory Gap.Wind

/-- Lower bound for the actual winding variance, with a volume-dependent
coefficient. The mean and second moment need not be assumed bounded. -/
theorem winding_variance_lower :
    ∀ᶠ s : ℝ in atTop, ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      logSide n ^ r * (7 * (2 * ∫ ω, Phi s n ω ∂law 3 s)^2 -
        24 * variance (Phi s n) (law 3 s)) < ε := fluctuation_lower

/-- Joint quantitative transfer of the first two winding moments.
All arc statistics are evaluated in the same clocks as the winding. -/
theorem winding_variance_transfer :
    ∀ᶠ s : ℝ in atTop, ∃ (R : ℕ → ℕ) (k : ℕ), admissible k R ∧
      BatchSmall (fun q n => markSquare s n (R n) (logRank q n) - coeff s n) ∧
      BatchSmall (fun q n => 24 * variance (Phi s n) (law 3 s) - 7 * coeff s n ^ 2 -
        13 * empiricalLoss s n (R n) (logRank q n) (coeff s n)) ∧
      ∀ K : ℝ, SelfAverages s K R ↔
        Tendsto (coeff s) atTop (𝓝 K) ∧ MomentUpper s (13*K^2/24) 2 := by
  filter_upwards [entry_coefficient,spread_transfer,self_iff] with s a b h
  obtain ⟨R,k,z,v,m,t,_⟩ := a
  exact ⟨R,k,z,t,b k R z v m,h k R z v m⟩

/-- All pins, including a solitary pin on a cycle, carry their actual displacement.
The first two moments determine the sharp variance test. -/
theorem independent_pins :
    ∀ᶠ s : ℝ in atTop,
      BatchSmall (fun q n => Pin.mean s (pinRate q n) n 0 - coeff s n) ∧
      BatchSmall (fun q n => 24 * windingMoment s 2 n - 13 * bernMoment s (pinRate q n) n 2) ∧
      BatchSmall (fun q n => finiteAbel s (pinRate q n) n - coeff s n) ∧
      ∀ K : ℝ, BernConcentration s K ↔
        Tendsto (coeff s) atTop (𝓝 K) ∧ MomentUpper s (13*K^2/24) 2 := by
  filter_upwards [bern_sampled,sparse_abel,bern_iff_moments] with s a b c
  exact ⟨a.1,a.2,b,c⟩

/-- The finite returns on the lattice contribute a negative power after
division by time. A single diagonal of finite pin means tests Physical. -/
theorem lattice_comparison :
    ∀ᶠ s : ℝ in atTop,
      PowerDecay (fun t => (Pin.stoppedSecond s t - rawSecond s t) / t) ∧
      ∀ N : ℕ → ℕ, (∀ᶠ m in atTop, m^8 ≤ N m) → ∀ K : ℝ,
        Physical s K ↔ 0 < K ∧
          Tendsto (fun m : ℕ => Pin.mean s (1/m) (N m) 0) atTop (𝓝 K) :=
  Pin.stopped_raw.and Pin.diagonal_iff

/-- Finite-volume criteria for the two scalar requirements of the strong theorem. -/
theorem pin_reduction :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ, 0 < K ∧ Joint s K ∧
      BernConcentration s K ∧
      Tendsto (fun m : ℕ => Pin.mean s (1/m) (m^8) 0) atTop (𝓝 K) := Pin.strong_iff_diagonal

/-- A finite permutation estimate. The phase is arbitrary and the second moment is exact. -/
theorem permutation_gaussian {I : Type} [Fintype I] [DecidableEq I]
    {c : I → I → ℝ} {R : ℝ} (h : ∀ i j, |c i j| ≤ R) (z : ∑ i, ∑ j, c i j = 0) :
    (∀ b : ℝ, |(Stein.draw I).E (fun σ => Real.cos (Stein.score c σ + b)) -
        Real.exp (-Stein.second c/2) * Real.cos b| ≤ Stein.second c * (12*R)) ∧
    (Stein.draw I).E (fun σ => Stein.score c σ ^ 4) ≤
      Stein.second c * (6*Stein.second c + 624*R^2) := ⟨Stein.gaussian h z,Stein.fourth h z⟩

/-- In the physical clock process, the ranked mark counts and winding sums obey a Fourier
comparison with their empirical covariance. No covariance limit is assumed. -/
theorem marked_fourier :
    ∀ᶠ s : ℝ in atTop, ∃ R k, admissible k R ∧ VectorOrder.VectorReorders s R ∧ SnapMix s R ∧
      (∀ (j : ℕ) (ζ : Fin j → R3) (x : (Fin j → ℝ) → ℝ),
        BatchSmall (fun q n => VectorOrder.avg s n (R n)
          (Blocks.discrepancy (I := Fin (logRank q n)) ζ x))) ∧
      ∀ K, VectorOrder.Diagonal s K R ↔ BernConcentration s K := Blocks.empirical_law

/-- Physical ranks and all three winding coordinates. The covariance on the
right is measured on the same clock sample, with independent auxiliary marks. -/
theorem physical_fourier :
    ∀ᶠ s : ℝ in atTop, ∃ R m, admissible m R ∧
      (∀ (k : ℕ) (ζ : Fin k → R3) (α : Fin k → ℝ) (β : ℝ), ∀ᶠ q : ℕ in atTop,
        Tendsto (fun n => (∫ ω, Blocks.observed s n ζ α β ω ∂law 3 s) -
          ∫ ω, Blocks.empirical (Fin (logRank q n)) s n (R n) ζ α β ω ∂law 3 s)
          atTop (𝓝 0)) ∧
      (∀ K, VectorOrder.Diagonal s K R ↔ BernConcentration s K) := by
  filter_upwards [Blocks.mixture_law] with s h
  obtain ⟨R,m,p,_,_,_,_,t,_,d⟩ := h
  exact ⟨R,m,p,t,d⟩

/-- For every fixed K ≥ 0, `WindingLimit s K` (including square uniform integrability and the rank tail) is
equivalent to two scalar moment tests. It implies the marked length and
one-axis endpoint limit in each direction and the fixed-window formula. -/
theorem scalar_closure :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, 0 ≤ K →
      (WindingLimit s K ↔ BernConcentration s K) ∧
      (WindingLimit s K ↔ Tendsto (coeff s) atTop (𝓝 K) ∧ MomentUpper s (13*K^2/24) 2) ∧
      (WindingLimit s K ↔ WindowLimit s K ∧ MomentUpper s (13*K^2/24) 2) ∧
      (WindingLimit s K → (∀ d, Blocks.AxisEnd s K d) ∧ WindowLimit s K) := by
  filter_upwards [scalar_criterion,scalar_winding_iff] with s a b
  exact fun K h => ⟨(a K h).1,b K h⟩

/-- One fixed window of positive width already determines the coefficient. -/
theorem single_window :
    ∀ᶠ s : ℝ in atTop, ∀ K a b : ℝ, 0 < a → a < b → b < 1 →
      (Tendsto (coeff s) atTop (𝓝 K) ↔
       Tendsto (fun n => ∫ ω, window s a b n ω ∂law 3 s) atTop (𝓝 (K*windowFactor a b))) := by
  filter_upwards [finite_window_all] with s f
  exact fun _ _ _ x y z => f.coeff_iff x y z

/-- The longest cycle alone detects the full endpoint law. The score
combines two directional contrasts on that cycle and is bounded. -/
theorem endpoint_closure :
    ∀ᶠ s : ℝ in atTop, ∃ R m, admissible m R ∧
      ∀ K : ℝ, 0 ≤ K →
        (RankedEnds s K ↔ Detect.Top s K) ∧
        (Detect.Top s K ↔ Detect.Score s K) ∧
        (Detect.Score s K ↔ Blocks.GramLimit s K R) ∧
        ((RankedEnds s K ∧ WindingLimit s K) ↔
          BernConcentration s K ∧ Detect.CrossLimit s K R) ∧
        ((RankedEnds s K ∧ WindingLimit s K) ↔ WindingLimit s K ∧
          Detect.Match s K (Detect.unitVec 0 + Detect.unitVec 1)) := by
  filter_upwards [Detect.endpoint_detection] with s g
  obtain ⟨R,m,p,_,_,_,_,_,t⟩ := g
  exact ⟨R,m,p,t⟩

/-- Uniform path comparison for the original independent roots and the same clocks.
The shuffled test keeps the actual ranked mark groups and randomizes only the
assignment of incoming vectors. No Gram limit or Gaussian limit is assumed. -/
theorem path_rearrangement :
    ∀ᶠ s : ℝ in atTop, ∃ R m, admissible m R ∧ VectorOrder.VectorReorders s R ∧ SnapMix s R ∧
      BatchSmall (fun q => Blocks.budgetAvg s R (logRank q)) ∧
      (∀ k (F : ArcRoot.Reader k) (L : ℝ), 0 ≤ L → ArcRoot.Light F →
        ArcRoot.Stable F L → ∀ᶠ q in atTop,
          Tendsto (fun n => testAt s n k (ArcRoot.read F) -
            VectorOrder.avg s n (R n)
              (ArcRoot.randomRead (I := Fin (logRank q n)) F)) atTop (𝓝 0)) ∧
      ∀ K : ℝ, 0 ≤ K → (RankedEnds s K ↔ Blocks.GramLimit s K R) := ArcRoot.rearrangement

/-- For every nonnegative coefficient, full uniform path convergence is
equivalent to the joint endpoint limit and to one bounded test on the longest cycle. -/
theorem uniform_paths :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, 0 ≤ K →
      (Joint s K ↔ RankedEnds s K) ∧ (Joint s K ↔ ArcRoot.FDD s K) ∧
      (Joint s K ↔ Detect.Top s K) ∧ (Joint s K ↔ Detect.Score s K) := by
  filter_upwards [path_closure] with s h K p
  obtain ⟨_,_,_,t⟩ := h
  obtain ⟨u,v,w,x,_⟩ := t K p
  exact ⟨u,v,w,x⟩

/-- Exact criterion for all conclusions, using two pin scales and one cross term. -/
theorem full_criteria :
    ∀ᶠ s : ℝ in atTop, ∃ R m, admissible m R ∧
      ∀ K : ℝ,
        (Conclusions s K ↔ 0 < K ∧ WidePin s K ∧ BernConcentration s K ∧
          Detect.CrossLimit s K R) ∧
        (Conclusions s K ↔ 0 < K ∧ WidePin s K ∧ BernConcentration s K ∧
          Detect.Match s K (Detect.unitVec 0 + Detect.unitVec 1)) := complete_iff

/-- Equivalent characterization of `StrongTheorem` in the original model, with no path limit appearing on the right. -/
theorem full_reduction :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ,
      0 < K ∧ Tendsto (fun m : ℕ => Pin.mean s (1/m) (m^8) 0) atTop (𝓝 K) ∧
      BernConcentration s K ∧ Detect.Match s K (Detect.unitVec 0 + Detect.unitVec 1) := complete_reduction

/-- Joint paths with all winding moments in the specification are equivalent to
one mean square test on the same Bernoulli pins along two directions. -/
theorem two_pin_paths :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, 0 ≤ K →
      ((Joint s K ∧ WindingLimit s K) ↔ Pin.TwoPins s K) := Pin.two_paths

/-- Exact criterion on the clock sample with no marks selected by cycle rank. -/
theorem two_pin_reduction :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ,
      0 < K ∧ Tendsto (fun m : ℕ => Pin.mean s (1/m) (m^8) 0) atTop (𝓝 K) ∧
      ∀ᶠ q : ℕ in atTop, Tendsto (fun n => Pin.twoLoss s (pinRate q n) n K) atTop (𝓝 0) := Pin.two_reduction

/-- Positive lower bound for the expected sum of squared true pin displacements at every density with sufficiently many expected pins. -/
theorem positive_arc_energy :
    ∀ᶠ s : ℝ in atTop, ∃ (b : ℝ) (f : ℕ → ℝ), 0 < b ∧ Polylog f ∧
      ∀ᶠ n in atTop, ∀ r ∈ Set.Ioc (0:ℝ) 1, f n ≤ r*V n → b ≤ Pin.mean s r n 0 := Gap.Conduct.mean_floor

/-- The two pin scales, twice the expected winding energy, and the unconditioned infinite-cycle variance in geometric average have a common positive lower bound. -/
theorem positive_coefficients :
    ∀ᶠ s : ℝ in atTop, ∃ b : ℝ, 0 < b ∧
      (∀ᶠ n in atTop, b ≤ coeff s n) ∧
      (∀ᶠ q in atTop, ∀ᶠ n in atTop, b ≤ Pin.mean s (pinRate q n) n 0) ∧
      (∀ᶠ m : ℕ in atTop, b ≤ Pin.mean s (1/m) (m^8) 0) ∧
      (∀ᶠ m : ℕ in atTop, b ≤ Abel.geometric (rawSecond s) m) := Gap.Conduct.two_scales

/-- Lower bounds for the variance and every positive-width window, with an unconditional ratio limit at any logarithmic accuracy. -/
theorem winding_ratios :
    ∀ᶠ s : ℝ in atTop, ∃ c : ℝ, 0 < c ∧
      (∀ᶠ n in atTop, c ≤ coeff s n ∧ c^2 ≤ variance (Phi s n) (law 3 s)) ∧
      ∀ a b : ℝ, 0 < a → a < b → b < 1 →
        (∀ᶠ n in atTop, c * windowFactor a b ≤ ∫ ω, window s a b n ω ∂law 3 s) ∧
        LogNegligible (fun n => (∫ ω, window s a b n ω ∂law 3 s) / coeff s n -
          windowFactor a b) := Gap.Conduct.positive_windows

/-- The sign of the coefficient is forced by either pin test. -/
theorem positive_tests :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ,
      (WidePin s K → 0 < K) ∧ (BernConcentration s K → 0 < K) ∧
      (WindingLimit s K ↔ BernConcentration s K) ∧
      ((Joint s K ∧ WindingLimit s K) ↔ Pin.TwoPins s K) ∧
      (Conclusions s K ↔ WidePin s K ∧ Pin.TwoPins s K) := Gap.Conduct.positive_criteria

/-- Equivalent characterization of `StrongTheorem` without a separate positivity hypothesis. -/
theorem pin_closure :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ, WidePin s K ∧ Pin.TwoPins s K := Gap.Conduct.reduction



/-- A finite bound on the squared tent averages of the current carried by
cycles avoiding both prescribed and independent pins, for the Poisson clocks. -/
theorem poisson_band_bound :
    ∀ {n T : ℕ} (d : Fin 3) {J k U : ℕ} {u ρ : ℝ} (S : Gap.Probe.Scales),
    3 ≤ n → Grid.RangeOK S.B (side n) J → ∀ P : Grid.Profile S.B,
    Grid.Room P.a J k → P.n = S.m → P.a.δ = 1/u^104 →
    Gap.Costs S.B S.m u S.s S.δ → 8*P.s.u ≤ S.s →
    S.ready (side n) J → S.withinRange (side n) T →
    Grid.capacity P.a S.i ≤ ρ * V n → ρ ∈ Set.Icc 0 1 → S.M ≤ U →
    ∀ A : Finset (Toth34.Torus.Point 3 n),
      Gap.diagonal (Gap.Conduct.world n) S.d ⊆ A →
      Gap.CurrentBand.average d A S.s ρ T ≤
        S.demand (V n) (side n) T (Gap.CurrentBand.residual S.s ρ n S.M U) := @Gap.CurrentBand.physical_bound

/-- Uniform decay of the squared tent averages above a logarithmic scale.
No limiting law for either arcs or windings is needed. -/
theorem current_band_decay :
    ∀ᶠ s : ℝ in atTop, ∃ q : ℕ, ∀ᶠ n in atTop, ∀ (k T : ℕ) (ρ : ℝ),
      Gap.Wind.logSide n ^ q ≤ (2:ℝ)^k →
      ((2:ℝ)^k)^800 ≤ T → 16*T ≤ side n →
      ((2:ℝ)^k)^800 ≤ ρ*V n → ρ ∈ Set.Icc 0 1 →
      ∀ W : Finset (Toth34.Torus.Point 3 n), Gap.diagonal (Gap.Conduct.world n) ((2^k)^2) ⊆ W →
      ∀ d : Fin 3, Gap.CurrentBand.average d W s ρ T ≤ V n / 2^k := Gap.CurrentBand.dyadic_decay

/-- Common deterministic pins for all sufficiently large tent widths. -/
theorem current_all_scales :
    ∀ᶠ s : ℝ in atTop, ∃ q J : ℕ, ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop,
    ∀ (l : ℕ) (ρ : ℝ), Gap.Wind.logSide n^q ≤ (2:ℝ)^l → ((2:ℝ)^l)^800 ≤ ρ*V n →
      ρ ∈ Set.Icc 0 1 → ρ^r*Gap.Wind.sideR n ≤ 1 →
      ∀ W : Finset (Toth34.Torus.Point 3 n), Gap.diagonal (Gap.Conduct.world n) ((2^l)^2) ⊆ W → W.card ≤ side n →
      ∀ k T : ℕ, J ≤ T → ((2:ℝ)^k)^800 ≤ T → (T:ℝ) ≤ ((2:ℝ)^k)^801 →
      16*T ≤ side n → ∀ d : Fin 3, Gap.CurrentBand.average d W s ρ T ≤ 14*(V n/2^(min k l)) := Gap.CurrentBand.all_scales

/-- Uniformly summable weighted dyadic bands for the physical current with only independent pins. -/
theorem current_tails :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, ∃ q : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, ∀ ρ : ℝ,
      Gap.Wind.logSide n^q ≤ ρ*V n → ρ ∈ Set.Icc 0 1 → ρ^r*Gap.Wind.sideR n ≤ 1 →
      ∀ d : Fin 3, (∑ i ∈ Finset.Ico J (Gap.Wind.lastLevel n+1),
        (i+1:ℝ)^k * Gap.CurrentBand.average d (∅ : Finset (Toth34.Torus.Point 3 n)) s ρ (2^i)) ≤ ε*V n := Gap.CurrentBand.pure_tails

/-- Volume-order bound for every fixed polynomial weight in the dyadic scale index. -/
theorem current_energy :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, ∃ (q : ℕ) (B : ℝ), 0 < B ∧
      ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, ∀ ρ : ℝ,
      Gap.Wind.logSide n^q ≤ ρ*V n → ρ ∈ Set.Icc 0 1 → ρ^r*Gap.Wind.sideR n ≤ 1 →
      ∀ d : Fin 3, (∑ i ∈ Finset.range (Gap.Wind.lastLevel n+1),
        (i+1:ℝ)^k * Gap.CurrentBand.average d (∅ : Finset (Toth34.Torus.Point 3 n)) s ρ (2^i)) ≤ B*V n := Gap.CurrentBand.pure_sum

/-- The two Bernoulli densities used in the coefficient and concentration tests. -/
theorem current_two_densities :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, ∀ᶠ q in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
      (∀ᶠ n in atTop, ∀ d : Fin 3,
        (∑ i ∈ Finset.Ico J (Gap.Wind.lastLevel n+1), (i+1:ℝ)^k *
          Gap.CurrentBand.average d (∅ : Finset (Toth34.Torus.Point 3 n)) s (Marks.pinRate q n) (2^i)) ≤ ε*V n) ∧
      (∀ᶠ m : ℕ in atTop, ∀ d : Fin 3,
        (∑ i ∈ Finset.Ico J (Gap.Wind.lastLevel (m^8)+1), (i+1:ℝ)^k *
          Gap.CurrentBand.average d (∅ : Finset (Toth34.Torus.Point 3 (m^8))) s (1/m) (2^i)) ≤ ε*V (m^8)) := Gap.CurrentBand.both_tails

set_option synthInstance.maxSize 512 in
open Classical Toth34.Grid Toth34.Torus Toth34.Slots MeshLift Gap.Conduct Gap.Wind in
/-- Spatial test bound for the fixed thinning, with a tail tending to zero. -/
theorem spatial_current_pairing :
    ∀ᶠ s : ℝ in atTop, ∃ (B k q : ℕ) (p D : ℝ), Ample B ∧ 0 < p ∧ p ≤ 1/2 ∧ 0 < D ∧
      Rapid (Gap.Conduct.loss B) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop,
        ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, ∀ ρ : ℝ,
          logSide n^q ≤ ρ*V n → ρ ∈ Set.Icc 0 1 → ρ^r * sideR n ≤ 1 →
          ∀ᶠ m in atTop, 0 ≤ chance s m ∧ chance s m ≤ p ∧
          ∃ L : List (Indices 3 n s m), (∃ l, (table n s m).order = L ++ l) ∧
            (lot n s ρ p m).prob (fun o => ¬light B p L o) ≤ Gap.Conduct.loss B n ∧
            (∀ d : Fin 3, (lot n s ρ p m).E (scenePrice B k 0 d (obstacles p L)) ≤ D*V n ∧
              (lot n s ρ p m).E (scenePrice B k h d (obstacles p L)) ≤ ε*V n) ∧
            ∀ o : draw n s m, light B p L o →
              ∃ ψ, placed (world n) B (Gap.level B n) (testLevel n) (obstacles p L o) ψ ∧
              ∀ d : Fin 3, ∀ f : Point 3 n → ℝ, ∀ i ≤ lastLevel n,
                Gap.Conduct.residue (sceneFlow d o) (f ∘ ψ) i ^ 2 ≤ scenePrice B k i d (obstacles p L) o *
                  (tor n).energy (obstacles p L o) f := Gap.Conduct.spatial_pairing

/-- Upper bound for the expected energy of actual arcs, uniform in the allowed pin densities. -/
theorem bounded_arc_energy :
    ∀ᶠ s : ℝ in atTop, ∃ (q : ℕ) (A : ℝ), 0 < A ∧
      ∀ e : ℕ, 0 < e → ∀ᶠ n in atTop, ∀ ρ ∈ Set.Ioc (0:ℝ) 1,
        logSide n^q ≤ ρ*V n → ρ^e*sideR n ≤ 1 → Pin.mean s ρ n 0 ≤ A := Gap.Conduct.uniform_mean

/-- A common finite upper bound for twice the expected winding energy, both pin tests in expectation, and the Abel mean. -/
theorem bounded_coefficients :
    ∀ᶠ s : ℝ in atTop, ∃ A : ℝ, 0 < A ∧
      (∀ᶠ n in atTop, coeff s n ≤ A) ∧
      (∀ᶠ q in atTop, ∀ᶠ n in atTop, Pin.mean s (pinRate q n) n 0 ≤ A) ∧
      (∀ᶠ m : ℕ in atTop, Pin.mean s (1/m) (m^8) 0 ≤ A) ∧
      (∀ᶠ m : ℕ in atTop, Abel.geometric (rawSecond s) m ≤ A) := Gap.Conduct.upper_scales

/-- Two-sided diffusive bounds at every integer time for the conditional variance on the infinite lattice. The same clock history is iterated. -/
theorem lattice_diffusive_bounds :
    ∀ᶠ s : ℝ in atTop, 0 < theta 3 s ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ, c*j ≤ varInfinite s j ∧ varInfinite s j ≤ C*j := Gap.Conduct.diffusive_variance

/-- Sublinear conditional differences of the anchor potential on two tori. The mesh,
gate thinning and exceptional sets are quantified in Gap.Pool.Finance and Gap.Pool.Windows. -/
theorem sublinear_windows :
    ∀ᶠ s : ℝ in atTop, ∃ (A : Gap.Pool.Setup) (b : ℝ) (q : ℕ),
      Gap.Pool.Finance s A b q ∧ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ Gap.Pool.Windows A b δ ε := Gap.Pool.sublinear

/-- Signed conditional gradients on paired, uniformly rooted meshes. Testable includes
the inner-box L¹ estimate for every axis under the original joint clock law. -/
theorem mixed_gradients :
    ∀ᶠ s : ℝ in atTop, ∃ (A : Gap.Pool.Setup) (b : ℝ) (q : ℕ),
      Gap.Sync.Matched s A b q ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ K r : ℕ,
      ∃ (τ : ℝ) (T : ℕ → Gap.Sync.Depth) (N : ℕ),
        0 < τ ∧ Gap.Sync.Panel.Regular s A b τ q T ∧ Gap.Sync.Panel.Testable s A b τ a T K r N := by
  filter_upwards [Gap.Sync.matched] with s u
  obtain ⟨A,b,q,v⟩ := u
  exact ⟨A,b,q,v,fun _ h z => Gap.Sync.Panel.comparison v h z⟩

/-- Uniform in the density region, with both pin scales and the lattice identification. -/
theorem uniform_arc_mean :
    ∀ᶠ s in atTop, ∃ (K : ℝ) (q : ℕ), 0 < K ∧ WidePin s K ∧ Gap.Sync.Panel.UniformMean s K q ∧
      Physical s K ∧ Tendsto (Marks.coeff s) atTop (𝓝 K) ∧ WindowLimit s K := Gap.Sync.Panel.pin_mean_limit

/-- Diffusion on the infinite cycle, the winding mean and every fixed window, together with ranked lengths and both mass tests. -/
theorem three_dimensional_diffusion :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      Construction 3 s ∧ Ranked s ∧ PairLimit s ∧ MassLimit s ∧ NoMiddle s ∧
      ∃ K : ℝ, Physical s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧ LimitLaw K ∧
        Tendsto (fun n => ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 (K/2)) ∧
        WindowLimit s K ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 7*K^2/24 - ε < variance (Phi s n) (law 3 s)) ∧
        (WindingLimit s K ↔ MomentUpper s (13*K^2/24) 2) := Gap.Sync.Panel.physical_limits

/-- The two simultaneous tests now determine the physical coefficient as well. -/
theorem two_pin_criterion :
    ∀ᶠ s : ℝ in atTop, ∀ K : ℝ, Conclusions s K ↔ Pin.TwoPins s K := Gap.Sync.Panel.bare_two

/-- Equivalent characterization of `StrongTheorem` using only one pin density per volume. -/
theorem strong_iff_two_pins :
    StrongTheorem ↔ ∀ᶠ s : ℝ in atTop, ∃ K : ℝ, Pin.TwoPins s K := Gap.Sync.Panel.two_sufficient

/-- Volume-normalized reference energies approximate bounded-fourth-moment variables at any fixed inverse logarithmic precision. -/
theorem reference_approximation :
    ∀ᶠ s : ℝ in atTop, ∃ (A : Gap.Pool.Setup) (β K : ℝ) (q : ℕ),
      Gap.Pool.Finance s A β q ∧ Physical s K ∧ Gap.Sync.Panel.Concentrates s A q K ∧
        Gap.Sync.Price.BoundedApprox s A := by
  filter_upwards [Gap.Sync.Price.suitable, Gap.Sync.Panel.trial_limit, uniform_arc_mean] with s a b c
  obtain ⟨A,β,q,u⟩ := a
  obtain ⟨Q,v⟩ := b
  obtain ⟨K,_,_,k,_,p,_⟩ := c
  exact ⟨A,β,K,max q Q,Gap.Sync.raise_finance u.1.1 (le_max_left ..),p,
    Gap.Sync.Panel.ref_concentration u.1 v k,u.bound⟩

/-- Mixed moment bound on the actual Poisson torus. H is the pin probability times the square of the total unmarked displacement. Z is the sum of squared marked arcs divided by the volume. -/
theorem unmarked_mixed_bound :
    ∀ᶠ s : ℝ in atTop, ∃ (K : ℝ) (q : ℕ), Physical s K ∧ Gap.Sync.Price.MixedUpper s K q := Gap.Sync.Price.poisson_upper

/-- Winding convergence in the repeated-clock model, including squared tails and uniform integrability. Each fixed axis is joint with all finitely many ranked lengths. -/
theorem three_dimensional_winding :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      Construction 3 s ∧ Ranked s ∧ PairLimit s ∧ MassLimit s ∧ NoMiddle s ∧
      ∃ K : ℝ, Physical s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧ LimitLaw K ∧
        (∀ d, Blocks.AxisEnd s K d) ∧ WindingLimit s K ∧ WindowLimit s K ∧
        Marks.BernConcentration s K ∧ (Conclusions s K ↔ Pin.BernSkew s (2*K)) := Marks.Coarse.complete_scalar

/-- With the physical coefficient identified, concentration along the sum of two axes is equivalent to `Conclusions s K`. -/
theorem one_skew_criterion :
    ∀ᶠ s : ℝ in atTop, ∀ K, Physical s K → (Conclusions s K ↔ Pin.BernSkew s (2*K)) := Marks.Coarse.skew_only

/-- Two-axis concentration in the original clock experiment, with the same coefficient as in the lattice variance limit. -/
theorem oblique_energy :
    ∀ᶠ s : ℝ in atTop, ∀ K, Physical s K → Pin.BernSkew s (2*K) := Marks.Coarse.slant_concentration

/-- The joint conclusion with uniqueness of the physical coefficient, the endpoint projection, and both pin estimates. -/
theorem three_dimensional_joint_unique :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Ranked s ∧ RankedEnds s K ∧ NoMiddle s ∧ Marks.BernConcentration s K ∧ Pin.BernSkew s (2*K) := Marks.Coarse.complete_joint

/-- Ranked lengths and continuous lifted paths, winding fluctuations, pair probability and fixed windows in three dimensions. -/
theorem three_dimensional_joint : StrongTheorem := Marks.Coarse.strong

/-- All requested conclusions, also testing any finite collection of ranked paths jointly with the winding energy of every cycle. -/
theorem three_dimensional_simultaneous :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Together.Simultaneous s K ∧ ∀ k, Tendsto (Together.finiteLaw s k) atTop
          (𝓝 (Together.infiniteLaw (theta 3 s) K k)) := Together.complete

/-- The actual regular conditional distribution given the decreasing PD(1) sequence, on all ranks of the limiting process. -/
theorem three_dimensional_conditional :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Together.Simultaneous s K ∧ Together.GivenLaw (theta 3 s) K := Together.conditional_complete

/-- Joint convergence, both conditional laws, the common diffusion rate in all three directions and both window formulas. -/
theorem three_dimensional_full :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Ranked s ∧ RankedEnds s K ∧ NoMiddle s ∧ FiniteWindow s ∧
        Together.Simultaneous s K ∧ Together.GivenLaw (theta 3 s) K ∧ Isotropy.Rate s K := Isotropy.complete

/-- After conditioning on all ranked masses and winding endpoints, the detrended paths are independent Brownian bridges. -/
theorem three_dimensional_bridges :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Ranked s ∧ RankedEnds s K ∧ NoMiddle s ∧ FiniteWindow s ∧
        Together.Simultaneous s K ∧ Together.GivenLaw (theta 3 s) K ∧ Isotropy.Rate s K ∧ Together.Pinned.Split K := Together.Pinned.complete

/-- All conclusions with the vanishing second and fourth order winding contributions below any deterministic subvolume cutoff. -/
theorem three_dimensional_with_tails :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Ranked s ∧ RankedEnds s K ∧ NoMiddle s ∧ FiniteWindow s ∧
        Together.Simultaneous s K ∧ Together.GivenLaw (theta 3 s) K ∧
        Isotropy.Rate s K ∧ Together.Pinned.Split K ∧
        ∀ M : ℕ → ℕ, Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0) →
          SmallCycles.Negligible s M := by
  obtain ⟨s₀,h₀,H⟩ := three_dimensional_bridges
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨K,c,u,r,e,m,f,j,g,i,b⟩ := H s hs
  exact ⟨K,c,u,r,e,m,f,j,g,i,b,fun _ => SmallCycles.negligible (h₀.trans_le hs) c⟩

end PD3
end

public section
namespace Interchange3D
set_option maxHeartbeats 290000
set_option maxRecDepth 2500
open Finset Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

/-- Each ring contributes the same signed step, also at the seam. -/
theorem wordLift_eq : wordLift = PD3.wordLift := by
  funext n w x
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    rw [wordLift, PD3.wordLift, ih]
    rfl

theorem lift_eq : lift = PD3.lift := by
  unfold lift
  rw [wordLift_eq]
  rfl

theorem sample_eq : sampleAt = PD3.sampleAt := by
  unfold sampleAt pathAt
  rw [lift_eq]
  rfl

theorem energy_eq : energy = PD3.energy := by
  unfold energy D
  rw [lift_eq]
  rfl

theorem phi_eq : Phi = PD3.Phi := by
  unfold Phi
  rw [energy_eq]
  rfl

theorem terminal_eq : terminal = PD3.terminal := by
  unfold terminal D
  rw [lift_eq]
  rfl

/-- The explicit mass in the public statement agrees even on a padded rank. -/
theorem pick_eq (n : ℕ) (C : Finset Loc) (x : Point 3 n) :
    pick n C x = (PD3.pick n C).mass x := by
  by_cases h : C.Nonempty ∧ C ⊆ sites 3 n
  · rw [pick, ite_eq_left h]
    exact (PD3.pick_mass n h.1 h.2 x).symm
  · have h' : ¬(C.Nonempty ∧ C ⊆ Toth34.sites 3 n) := h
    rw [pick, ite_eq_right h, PD3.pick, dite_eq_right h']
    rfl

/-- The product in the statement is the actual joint root law. -/
theorem roots_eq (s : ℝ) (n k : ℕ) (ω : Ω) (r : Fin k → Point 3 n) :
    roots s n k ω r = (PD3.roots s n k ω).mass r := by
  unfold roots
  simp_rw [pick_eq]
  rfl

/-- The test integral on the finite torus uses the very same continuous paths. -/
theorem test_eq (s : ℝ) (n k : ℕ) (φ : Observation k → ℝ) :
    testAt s n k φ = PD3.testAt s n k φ := by
  unfold testAt conditional
  simp_rw [roots_eq, sample_eq]
  rfl

/-- Attach the full sum of squares to the same sample of paths. -/
theorem record_eq (s : ℝ) (n k : ℕ) (g : Together.Record k → ℝ) :
    Together.test s n k g = PD3.Together.test s n k g := by
  unfold Together.test Together.evaluate
  simp_rw [roots_eq, sample_eq, phi_eq]
  rfl

theorem window_eq : window = PD3.window := by
  unfold window
  rw [energy_eq]
  rfl

theorem short_eq : shortEnergy = PD3.shortEnergy := by
  unfold shortEnergy
  rw [energy_eq]
  rfl

theorem fourth_eq : SmallCycles.fourth = PD3.SmallCycles.fourth := by
  unfold SmallCycles.fourth
  rw [energy_eq]
  rfl

/-- The independent reader's version has exactly the original conclusions. -/
theorem conclusions_iff (s K : ℝ) : Conclusions s K ↔ PD3.Conclusions s K := by
  unfold Conclusions Joint WindingLimit WindingTail SquareUI WindowLimit windTail
  simp_rw [test_eq, phi_eq, terminal_eq, window_eq]
  rfl

theorem simultaneous_iff (s K : ℝ) :
    Together.Simultaneous s K ↔ PD3.Together.Simultaneous s K := by
  unfold Together.Simultaneous
  simp_rw [record_eq]
  rfl

theorem negligible_iff (s : ℝ) (M : ℕ → ℕ) :
    SmallCycles.Negligible s M ↔ PD3.SmallCycles.Negligible s M := by
  unfold SmallCycles.Negligible
  rw [phi_eq, short_eq, fourth_eq]
  rfl

/-- The ranked path and winding theorem in the independent statement vocabulary. -/
theorem ranked_paths_and_winding :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Ranked s ∧ RankedEnds s K ∧ NoMiddle s ∧ FiniteWindow s ∧
        Together.Simultaneous s K ∧ Together.GivenLaw (theta 3 s) K ∧
        Isotropy.Rate s K ∧ Together.Pinned.Split K ∧
        ∀ M : ℕ → ℕ, Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0) →
          SmallCycles.Negligible s M := by
  obtain ⟨s₀,h₀,H⟩ := PD3.three_dimensional_with_tails
  refine ⟨s₀,h₀,fun s hs => ?_⟩
  obtain ⟨K,c,u,r,t,m,w,j,p,i,q,z⟩ := H s hs
  refine ⟨K,(conclusions_iff s K).mpr c,u,r,?_,m,?_,(simultaneous_iff s K).mpr j,p,i,q,
    fun M h => (negligible_iff s M).mpr (z M h)⟩
  · unfold RankedEnds
    rw [terminal_eq]
    exact t
  · unfold FiniteWindow
    rw [phi_eq, window_eq]
    exact w

end Interchange3D
