module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.GetD
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.SpecificCodomains.ContinuousMap
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Ranked cycles, paths and winding in three-dimensional random interchange

Start at the identity. Each undirected nearest-neighbor bond rings at rate one.
At fixed time s freeze the permutation and the whole clock history. Iteration
traverses the cycles of that one permutation. Give each cycle weight one.

Fix any sufficiently large real time s and take the limit through all integer
side lengths n + 3 with n tending to infinity.
Rank and coordinate indices start at zero. After independent uniform rooting,
a cycle of length j is followed for j periods, with linear interpolation and
spatial scale the square root of the volume. A missing rank has zero size and
zero path. Convergence is tested at any fixed finite number of ranks.

The limiting masses are the decreasing uniform stick pieces times the infinite
cycle density. Conditional on the pieces, one Brownian increment per axis is
shared by all ranks. Its subtraction gives the negative cross covariance and
forces the endpoint sum to vanish. The same endpoints determine the limit of
the energy summed over every cycle. See `Conclusions` for the core limits,
`Together.Simultaneous` for their joint law, `Together.Pinned.Split` for the
conditional bridges and `SmallCycles.Negligible` for cutoffs of order o(volume).

The coefficient K equals the infinite-cycle density times the limiting
conditional variance per period in one direction on the infinite lattice.
The mean and variance of the energy converge to K/2 and 7K²/24. Neither
convergence nor the orbit law relies on resampling the clocks at each step.
-/

@[expose] public section
noncomputable section
open Classical Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Interchange3D

/-! ## Clock law and permutation -/

/-- No return in the first a positive iterates. -/
def Long {X : Type} (π : X → X) (x : X) (a : ℕ) : Prop :=
  ∀ i < a, π^[i+1] x ≠ x
/-- Vertices of V visited by iterating from x. -/
def orbitIn {X : Type} (V : Finset X) (π : X → X) (x : X) : Finset X :=
  V.filter fun y => ∃ n : ℕ, π^[n] x = y
/-- Same-cycle probability for two uniform draws with replacement. -/
def pairMass {X : Type} (V : Finset X) (π : X → X) : ℝ :=
  (∑ x ∈ V, ((orbitIn V π x).card : ℝ)) / (V.card : ℝ)^2

/-- An integer vector in d dimensions. -/
abbrev Site (d : ℕ) := Fin d → ℤ
/-- A bond indexed by its base and positive direction. -/
abbrev Edge (d : ℕ) := Site d × Fin d
/-- A count and a sequence of relative times. -/
abbrev Clock := ℕ × (ℕ → unitInterval)
/-- One time slice of all bond clocks. -/
abbrev Layer (d : ℕ) := Edge d → Clock
/-- Sequence of slices, of which only a finite prefix is used. -/
abbrev Sample (d : ℕ) := ℕ → Layer d
/-- Bond and local ring index. -/
abbrev Tick (d : ℕ) := Edge d × ℕ
/-- Number of equal slices of the interval [0,s]. -/
def pieces (s : ℝ) : ℕ := ⌈16 * s⌉₊ + 1
/-- Mean ring count per bond per slice. -/
def rate (s : ℝ) : ℝ≥0 := (s / pieces s).toNNReal
/-- Poisson count and independent uniform times. -/
def clockLaw (s : ℝ) : Measure Clock :=
  (poissonMeasure (rate s)).prod (Measure.infinitePi fun _ : ℕ => volume)
/-- Independent clocks across bonds. -/
def layerLaw (d : ℕ) (s : ℝ) : Measure (Layer d) := Measure.infinitePi fun _ => clockLaw s
/-- Independent slices covering one period. -/
def law (d : ℕ) (s : ℝ) : Measure (Sample d) := Measure.infinitePi fun _ => layerLaw d s
/-- First coordinate in the centered box of side L+3. -/
def lo (L : ℕ) : ℤ := -(((L + 3) / 2 : ℕ) : ℤ)
/-- Upper endpoint of the centered coordinate interval. -/
def hi (L : ℕ) : ℤ := lo L + L + 2
/-- Integer representatives of the torus. -/
def sites (d L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => Finset.Icc (lo L) (hi L)
/-- Each undirected nearest-neighbor bond once. -/
def bonds (d L : ℕ) : Finset (Edge d) := sites d L ×ˢ Finset.univ
/-- Advance by one, with periodic wrap. -/
def nextCoord (L : ℕ) (z : ℤ) : ℤ := if z = hi L then lo L else z + 1
variable {d : ℕ}
/-- Other endpoint of the bond on the torus. -/
def endpoint (L : ℕ) (e : Edge d) : Site d :=
  fun i => if i = e.2 then nextCoord L (e.1 i) else e.1 i
/-- Rings on F in this slice. -/
def ticks (F : Finset (Edge d)) (c : Layer d) : Finset (Tick d) :=
  F.biUnion fun e => (Finset.range (c e).1).image fun i => (e, i)
/-- Order by time, then edge and ring index. -/
def key (c : Layer d) (t : Tick d) : unitInterval ×ₗ Lex (Site d) ×ₗ Fin d ×ₗ ℕ :=
  toLex ((c t.1).2 t.2, toLex (toLex t.1.1, toLex (t.1.2, t.2)))
/-- Total order induced by the chronological key. -/
@[instance_reducible] def tickOrder (c : Layer d) : LinearOrder (Tick d) :=
  LinearOrder.lift' (key c) (by
    intro a b h
    let restore : unitInterval ×ₗ Lex (Site d) ×ₗ Fin d ×ₗ ℕ → Tick d := fun k =>
      let x := ofLex (ofLex k).2
      let y := ofLex x.2
      ((ofLex x.1, y.1), y.2)
    exact congrArg restore h)
/-- Rings sorted in time order, including repetitions. -/
def word (F : Finset (Edge d)) (c : Layer d) : List (Tick d) :=
  letI : LinearOrder (Tick d) := tickOrder c
  (ticks F c).sort (fun a b => (tickOrder c).le a b)
/-- Apply the listed transpositions from left to right. -/
def run (f : Edge d → Site d) (w : List (Tick d)) (x : Site d) : Site d :=
  w.foldl (fun y t => Equiv.swap t.1.1 (f t.1) y) x
/-- Permutation from one period, starting at the identity. -/
def box (s : ℝ) (L : ℕ) (ω : Sample d) (x : Site d) : Site d :=
  (List.range (pieces s)).foldl
    (fun y i => run (endpoint L) (word (bonds d L) (ω i)) y) x
/-- Stabilized image on growing tori, defaulting to x. -/
def lattice (s : ℝ) (ω : Sample d) (x : Site d) : Site d :=
  if h : ∃ y, ∀ᶠ L in atTop, box s L ω x = y then h.choose else x
/-- No positive iterate returns to x. -/
def InfiniteAt {X : Type} (π : X → X) (x : X) : Prop :=
  ∀ i : ℕ, π^[i+1] x ≠ x
/-- Probability of no return through step a. -/
def torusTail (d : ℕ) (s : ℝ) (a L : ℕ) : ℝ :=
  (law d s).real {ω | Long (box s L ω) 0 a}
/-- Probability of an infinite cycle through the origin. -/
def theta (d : ℕ) (s : ℝ) : ℝ := (law d s).real {ω | InfiniteAt (lattice s ω) 0}
/-- Annealed same-cycle probability on the torus. -/
def pairProb (d : ℕ) (s : ℝ) (L : ℕ) : ℝ :=
  ∫ ω, pairMass (sites d L) (box s L ω) ∂law d s
/-- Probability law, measurable lattice action, bijectivity and stabilization. -/
def Construction (d : ℕ) (s : ℝ) : Prop :=
  IsProbabilityMeasure (law d s) ∧
  (∀ x, Measurable (fun ω : Sample d => lattice s ω x)) ∧
  (∀ᵐ ω ∂law d s, Function.Bijective (lattice s ω) ∧
    ∀ x n, ∀ᶠ L in atTop, (box s L ω)^[n] x = (lattice s ω)^[n] x)
variable {dim : ℕ}
/-- Positive unit vector. -/
def step (b : Fin dim) : Site dim := fun i => if i = b then 1 else 0
namespace Slots
/-- Chronological list of bonds in a slice. -/
def edgeWord (F : Finset (Edge dim)) (c : (Layer dim)) := (word F c).map Prod.fst
end Slots
namespace Period
/-- Concatenate the first n slice words. -/
def ordered (F : Finset (Edge dim)) (n : ℕ) (ω : (Sample dim)) :=
  (List.range n).flatMap (fun i => Slots.edgeWord F (ω i))
end Period

/-- A site of the finite torus. -/
abbrev Point (d L : ℕ) := ↥(sites d L)

open Finset

/-! ## Torus observables, ranks and independent roots -/

/-- Clock sample in dimension three. -/
abbrev Ω := Sample 3
/-- Physical side length. -/
def side (n : ℕ) := n + 3
/-- Number of vertices. -/
def volumeN (n : ℕ) := (side n)^3
/-- Volume as a real number. -/
def V (n : ℕ) : ℝ := volumeN n

variable {X : Type} [DecidableEq X]
/-- Lattice site in three dimensions. -/
abbrev Loc := Site 3
/-- Index of a three-dimensional bond. -/
abbrev Bond3 := Edge 3
/-- Distinct orbits inside A. -/
def cycles (A : Finset X) (π : X → X) := A.image (orbitIn A π)
/-- Orbits of the one-period permutation. -/
def loops (s : ℝ) (n : ℕ) (ω : Ω) : Finset (Finset Loc) :=
  cycles (sites 3 n) (box s n ω)

/-- Diffusive length cutoff. -/
def square (n : ℕ) : ℕ := (side n)^2
/-- Number of sites on cycles longer than t. -/
def longCount (s : ℝ) (n t : ℕ) (ω : Ω) : ℕ :=
  ∑ C ∈ (loops s n ω).filter (fun C => t < C.card), C.card
/-- Moving normalization with unrounded expectation. -/
def Nm (s : ℝ) (n : ℕ) : ℝ :=
  (square n:ℝ) + ∫ ω, (longCount s n (square n) ω:ℝ) ∂law 3 s
/-- Mass at intermediate lengths vanishes as the lower cutoff grows after the volume limit. -/
def NoMiddle (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    torusTail 3 s k n - torusTail 3 s (square n) n < ε

/-- Signed unit displacement, including seam crossings. -/
def jump (n : ℕ) (e : Bond3) (x : Loc) : Loc :=
  (if x = e.1 then step e.2 else 0) - if x = endpoint n e then step e.2 else 0
/-- Lifted displacement while executing a word. -/
def wordLift (n : ℕ) : List Bond3 → Loc → Loc
  | [], _ => 0
  | e::w, x => jump n e x + wordLift n w (Equiv.swap e.1 (endpoint n e) x)
/-- One period of actual ordered torus bonds. -/
def history (s : ℝ) (n : ℕ) : Ω → List Bond3 :=
  Period.ordered (bonds 3 n) (pieces s)
/-- One-period displacement from each site. -/
def lift (s : ℝ) (n : ℕ) (ω : Ω) := wordLift n (history s n ω)
/-- Lifted sum around a cycle. -/
def D (s : ℝ) (n : ℕ) (ω : Ω) (C : Finset Loc) : Loc :=
  ∑ x ∈ C, lift s n ω x
/-- Squared first displacement divided by volume. -/
def energy (s : ℝ) (n : ℕ) (ω : Ω) (C : Finset Loc) : ℝ :=
  (D s n ω C 0 : ℝ) ^ 2 / V n
/-- Energy summed over all cycles. -/
def Phi (s : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ C ∈ loops s n ω, energy s n ω C
/-- Energy inside a closed relative length window. -/
def window (s a b : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ C ∈ (loops s n ω).filter (fun C => (C.card:ℝ) / Nm s n ∈ Set.Icc a b),
    energy s n ω C
/-- Energy on cycles of length at most t. -/
def shortEnergy (s : ℝ) (n t : ℕ) (ω : Ω) : ℝ :=
  ∑ C ∈ (loops s n ω).filter (fun C => C.card ≤ t), energy s n ω C

/-- Decreasing size, breaking ties by a fixed code. -/
def rankKey (C : Finset Loc) : ℕᵒᵈ ×ₗ ℕ := toLex (OrderDual.toDual C.card, Encodable.encode C)
/-- Order induced by the rank key. -/
@[instance_reducible] def rankOrder : LinearOrder (Finset Loc) :=
  LinearOrder.lift' rankKey fun _ _ h =>
    Encodable.encode_injective (congrArg (fun p : ℕᵒᵈ ×ₗ ℕ => (ofLex p).2) h)
/-- List of cycles in rank order. -/
def ranked (cs : Finset (Finset Loc)) : List (Finset Loc) :=
  letI : LinearOrder (Finset Loc) := rankOrder
  cs.sort rankOrder.le
/-- Zero-based rank, padded with the empty set. -/
def entry (cs : Finset (Finset Loc)) (i : ℕ) := (ranked cs).getD i ∅
/-- Orbit of a given rank. -/
def cycleAt (s : ℝ) (n : ℕ) (ω : Ω) := entry (loops s n ω)
/-- Length at that rank. -/
def lengthAt (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) := (cycleAt s n ω i).card
/-- Length as a fraction of the torus. -/
def share (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) := (lengthAt s n ω i:ℝ) / V n

/-- Three real coordinates. -/
abbrev R3 := Fin 3 → ℝ
/-- Continuous path on the unit interval with the uniform topology. -/
abbrev Trajectory := C(unitInterval, R3)
/-- Fraction of step k completed by relative time u. -/
def ramp (u : ℝ) (j k : ℕ) := min 1 (max 0 (u*j - k))
/-- Accumulate j linearly interpolated steps at inverse square root volume scale. -/
def linearPath (n j : ℕ) (f : ℕ → Loc) : Trajectory where
  toFun u d := (∑ k ∈ range j, ramp u j k * (f k d:ℝ)) / Real.sqrt (V n)
  continuous_toFun := by
    unfold ramp
    apply continuous_pi
    intro i
    fun_prop
/-- Follow the same clock history from x on every step. -/
def pathAt (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) (x : Loc) : Trajectory :=
  linearPath n (lengthAt s n ω i) fun k => lift s n ω ((box s n ω)^[k] x)

/-- Uniform root on a cycle, with an unused uniform site for a missing rank. -/
def pick (n : ℕ) (C : Finset Loc) (x : Point 3 n) : ℝ :=
  if C.Nonempty ∧ C ⊆ sites 3 n then
    if x.val ∈ C then 1 / (C.card:ℝ) else 0
  else 1 / (Fintype.card (Point 3 n):ℝ)
/-- Independent root masses conditional on the clocks. -/
def roots (s : ℝ) (n K : ℕ) (ω : Ω) (r : Fin K → Point 3 n) : ℝ :=
  ∏ i, pick n (cycleAt s n ω i.val) (r i)
/-- First K size fractions and rooted paths. -/
abbrev Observation (K : ℕ) := Fin K → ℝ × Trajectory
/-- Observations from specified roots. -/
def sampleAt (s : ℝ) (n K : ℕ) (ω : Ω) (r : Fin K → Point 3 n) : Observation K :=
  fun i => (share s n ω i.val,pathAt s n ω i.val (r i).val)
/-- Average of a test over the roots at fixed clocks. -/
def conditional (s : ℝ) (n K : ℕ) (φ : Observation K → ℝ) (ω : Ω) : ℝ :=
  ∑ r, roots s n K ω r * φ (sampleAt s n K ω r)
/-- Average of the path and size test over clocks and roots. -/
def testAt (s : ℝ) (n K : ℕ) (φ : Observation K → ℝ) : ℝ :=
  ∫ ω, conditional s n K φ ω ∂law 3 s

/-- Lifted cycle displacement divided by the square root of the volume. -/
def terminal (s : ℝ) (n : ℕ) (ω : Ω) (i : ℕ) : R3 :=
  fun d => (D s n ω (cycleAt s n ω i) d:ℝ) / Real.sqrt (V n)
/-- Energy after the first K ranks. -/
def windTail (s : ℝ) (n K : ℕ) (ω : Ω) :=
  Phi s n ω - ∑ i ∈ range K, terminal s n ω i 0 ^ 2

/-- Fractions for successive breaks of a unit stick. -/
abbrev Sticks := ℕ → unitInterval
/-- Law of independent uniform fractions. -/
def sticks : Measure Sticks := Measure.infinitePi fun _ => volume
/-- Unbroken length just before break j. -/
def remainder (u : Sticks) (j : ℕ) : ℝ :=
  ∏ k ∈ range j, (1 - (u k:ℝ))
/-- Portion removed at break j. -/
def piece (u : Sticks) (j : ℕ) : ℝ := remainder u j * (u j:ℝ)
/-- Order by size, preferring earlier ties. -/
def stickKey (w : ℕ → ℝ) (j : ℕ) : ℝ ×ₗ ℕᵒᵈ :=
  toLex (w j, OrderDual.toDual j)
/-- Positive piece j has exactly i predecessors. -/
def atRank (w : ℕ → ℝ) (i j : ℕ) :=
  0 < w j ∧ ∃ T : Finset ℕ, T.card = i ∧ ∀ k, k ∈ T ↔ stickKey w j < stickKey w k
/-- Piece at rank i, with zero padding. -/
def descending (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑' j, if atRank w i j then w j else 0
/-- Ranked stick lengths. -/
def pd (u : Sticks) := descending (piece u)
/-- Poisson–Dirichlet law with parameter one. -/
def PD1 : Measure (ℕ → ℝ) := sticks.map pd

/-! ## Stick breaking and the Gaussian path construction -/

open ProbabilityTheory.BrownianReal
/-- Real coordinates on nonnegative times. -/
abbrev Raw := ℝ≥0 → ℝ
/-- Continuous real paths on the real line. -/
abbrev Noise := C(ℝ, ℝ)
/-- Projective Brownian finite-dimensional law. -/
def gauss : Measure Raw :=
  projectiveLimit (α := fun _ => ℝ) projectiveFamily isProjectiveMeasureFamily_projectiveFamily
/-- Time on the dyadic mesh. -/
def meshTime (n j : ℕ) : ℝ≥0 := j / 2^n
/-- Left mesh index, clipped below at zero. -/
def place (n : ℕ) (t : ℝ) : ℕ := ⌊t * 2^n⌋₊
/-- Evaluation at the left mesh point. -/
def stair (n : ℕ) (w : Raw) (t : ℝ) : ℝ := w (meshTime n (place n t))
/-- Limit of the dyadic evaluations. -/
def dyadicLimit (w : Raw) (t : ℝ) := limUnder atTop fun n => stair n w t
/-- Continuous version, defaulting to zero off its domain. -/
def smooth (w : Raw) : Noise := ContinuousMap.mkD (dyadicLimit w) 0
/-- Law of the resulting Brownian path. -/
def wiener : Measure Noise := gauss.map smooth

/-- Independent stick and Brownian inputs. -/
def target : Measure (Sticks × Noise) := sticks.prod wiener
/-- Start of block i in the unit interval for axis d. -/
def offset (p : ℕ → ℝ) (i : ℕ) (d : Fin 3) : ℝ :=
  (d.val:ℝ) + ∑ j ∈ range i, p j
/-- Increment over a block of length l. -/
def incr (a l : ℝ) (w : Noise) := w (a+l) - w a
/-- Scaled block increments tied by one common subtraction per axis. -/
def bridge (K : ℝ) (p : ℕ → ℝ) (w : Noise) (i : ℕ) : Trajectory where
  toFun u d := Real.sqrt K * (incr (offset p i d) (p i * (u:ℝ)) w -
    p i * (u:ℝ) * incr d.val 1 w)
  continuous_toFun := by
    apply continuous_pi
    intro d
    unfold incr
    fun_prop
/-- Limiting sizes and paths at the first k ranks. -/
def limiting (θ K : ℝ) (k : ℕ) (z : Sticks × Noise) : Observation k :=
  fun i => (θ * pd z.1 i.val, bridge K (pd z.1) z.2 i.val)
/-- Squared first endpoint coordinate. -/
def wSq (K : ℝ) (z : Sticks × Noise) (i : ℕ) : ℝ :=
  bridge K (pd z.1) z.2 i 1 0 ^ 2
/-- Sum of these squares over all ranks. -/
def phiInf (K : ℝ) (z : Sticks × Noise) : ℝ := ∑' i, wSq K z i
/-- Within-axis covariance including the negative cross term. -/
def cov (K : ℝ) (p : ℕ → ℝ) (i j : ℕ) (u v : unitInterval) (d e : Fin 3) : ℝ :=
  if d = e then K * ((if i = j then p i * min (u:ℝ) (v:ℝ) else 0) -
    p i * p j * (u:ℝ) * (v:ℝ)) else 0
/-- One scalar path coordinate at time u. -/
def coordinate (K : ℝ) (p : ℕ → ℝ) (i : ℕ) (u : unitInterval) (d : Fin 3)
    (w : Noise) : ℝ := bridge K p w i u d
/-- Scalar process indexed by rank, time and axis. -/
def scalarProcess (K : ℝ) (p : ℕ → ℝ) (a : ℕ × unitInterval × Fin 3) :=
  coordinate K p a.1 a.2.1 a.2.2

/-! ## Physical coefficient and limit statements -/

/-- The origin belongs to an infinite cycle. -/
def infiniteOrigin (s : ℝ) : Set Ω := {ω | InfiniteAt (lattice s ω) 0}
/-- First coordinate after k frozen periods from zero. -/
def latticeDisplacement (s : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ((lattice s ω)^[k] (0 : Loc)) 0
/-- Conditional mean on the infinite-cycle event. -/
def meanInfinite (s : ℝ) (k : ℕ) : ℝ :=
  (∫ ω in infiniteOrigin s, latticeDisplacement s k ω ∂law 3 s) / theta 3 s
/-- Conditional variance on that event. -/
def varInfinite (s : ℝ) (k : ℕ) : ℝ :=
  (∫ ω in infiniteOrigin s, (latticeDisplacement s k ω - meanInfinite s k)^2 ∂law 3 s) /
    theta 3 s
/-- Positive density and variance rate, with K their product. -/
def Physical (s K : ℝ) : Prop :=
  0 < theta 3 s ∧ 0 < K ∧
  (∀ k, IntegrableOn (latticeDisplacement s k) (infiniteOrigin s) (law 3 s) ∧
    IntegrableOn (fun ω => latticeDisplacement s k ω ^ 2) (infiniteOrigin s) (law 3 s)) ∧
  ∃ κ : ℝ, 0 < κ ∧ K = theta 3 s * κ ∧
    Tendsto (fun k => varInfinite s k / k) atTop (𝓝 κ)
/-- Conditional Gaussian law and zero sum of endpoints. -/
def GaussianDescription (K : ℝ) : Prop :=
  ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) → HasSum p 1 →
    IsGaussianProcess (scalarProcess K p) wiener ∧
    (∀ i u d, (∫ w, coordinate K p i u d w ∂wiener) = 0) ∧
    (∀ i j u v d e, covariance (coordinate K p i u d) (coordinate K p j v e) wiener =
      cov K p i j u v d e) ∧
    ∀ w, Tendsto (fun k => ∑ i ∈ range k, bridge K p w i 1) atTop (𝓝 0)
/-- Normalization, stick mass, Gaussian paths and winding moments. -/
def LimitLaw (K : ℝ) : Prop :=
  IsProbabilityMeasure PD1 ∧ IsProbabilityMeasure wiener ∧ IsProbabilityMeasure target ∧
  Measurable pd ∧
  (∀ᵐ u ∂sticks, (∀ i, 0 ≤ pd u i) ∧ Antitone (pd u) ∧ HasSum (pd u) 1) ∧
  GaussianDescription K ∧
  (∀ θ k, Measurable (limiting θ K k)) ∧
  (∀ᵐ z ∂target, Summable (wSq K z)) ∧
  Integrable (phiInf K) target ∧ Integrable (fun z => phiInf K z ^ 2) target ∧
  (∫ z, phiInf K z ∂target) = K/2 ∧ variance (phiInf K) target = 7*K^2/24
/-- Joint weak convergence in finite products of the uniform path space and the reals. -/
def Joint (s K : ℝ) : Prop :=
  ∀ k : ℕ, ∀ φ : Observation k →ᵇ ℝ, Tendsto (fun n => testAt s n k φ) atTop
    (𝓝 (∫ z, φ (limiting (theta 3 s) K k z) ∂target))
/-- Weak convergence of each finite list of size fractions. -/
def Ranked (s : ℝ) : Prop :=
  ∀ k : ℕ, ∀ φ : (Fin k → ℝ) →ᵇ ℝ,
    Tendsto (fun n => ∫ ω, φ (fun i => share s n ω i.val) ∂law 3 s) atTop
      (𝓝 (∫ u, φ (fun i => theta 3 s * pd u i.val) ∂sticks))
/-- Sizes together with three-axis endpoints. -/
def RankedEnds (s K : ℝ) : Prop :=
  ∀ k : ℕ, ∀ φ : (Fin k → ℝ × R3) →ᵇ ℝ,
    Tendsto (fun n => ∫ ω, φ (fun i =>
      (share s n ω i.val,terminal s n ω i.val)) ∂law 3 s) atTop
      (𝓝 (∫ z, φ (fun i =>
        (theta 3 s * pd z.1 i.val,bridge K (pd z.1) z.2 i.val 1)) ∂target))
/-- The discarded winding energy vanishes in iterated mean square. -/
def WindingTail (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    (∫ ω, windTail s n k ω ^ 2 ∂law 3 s) < ε
/-- Uniform integrability of the squared energy. -/
def SquareUI (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n,
    (∫ ω in {ω | R < Phi s n ω}, Phi s n ω ^ 2 ∂law 3 s) < ε
/-- Energy tails, law, first moment and variance. -/
def WindingLimit (s K : ℝ) : Prop :=
  WindingTail s ∧ SquareUI s ∧
  (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ ω, φ (Phi s n ω) ∂law 3 s) atTop
    (𝓝 (∫ z, φ (phiInf K z) ∂target))) ∧
  Tendsto (fun n => ∫ ω, Phi s n ω ∂law 3 s) atTop (𝓝 (K/2)) ∧
  Tendsto (fun n => variance (Phi s n) (law 3 s)) atTop (𝓝 (7*K^2/24))
/-- Limit for two independent sites sampled with replacement. -/
def PairLimit (s : ℝ) : Prop := Tendsto (pairProb 3 s) atTop (𝓝 (theta 3 s ^ 2 / 2))
/-- The normalized moving scale tends to the infinite-cycle density. -/
def MassLimit (s : ℝ) : Prop :=
  Tendsto (fun n => Nm s n / V n) atTop (𝓝 (theta 3 s))
/-- Integral of one minus relative size from a to b. -/
def windowFactor (a b : ℝ) : ℝ := (b-a)-(b^2-a^2)/2
/-- Exact expected energy in each fixed interior window. -/
def WindowLimit (s K : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    Tendsto (fun n => ∫ ω, window s a b n ω ∂law 3 s) atTop (𝓝 (K*windowFactor a b))
/-- The same formula with twice the finite-volume mean. -/
def FiniteWindow (s : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    Tendsto (fun n => (∫ ω, window s a b n ω ∂law 3 s) -
      (2 * ∫ ω, Phi s n ω ∂law 3 s) * windowFactor a b) atTop (𝓝 0)
/-- Core joint, winding, pair and window assertions. -/
def Conclusions (s K : ℝ) : Prop :=
  Construction 3 s ∧ Physical s K ∧ LimitLaw K ∧ Joint s K ∧
    WindingLimit s K ∧ PairLimit s ∧ MassLimit s ∧ WindowLimit s K

/-! ## Joint law and conditional bridges -/

/-- Finiteness for disintegration. Normalization is a conclusion. -/
instance targetFinite : IsFiniteMeasure target := by
  unfold target sticks wiener gauss
  infer_instance

set_option synthInstance.maxSize 800
namespace Together
/-- The finite observations and one scalar. -/
abbrev Record (k : ℕ) := Observation k × ℝ
/-- Conditional test including a clock observable. -/
def evaluate (s : ℝ) (n k : ℕ) (Y : Ω → ℝ) (g : Record k → ℝ) (ω : Ω) :=
  ∑ r, roots s n k ω r * g (sampleAt s n k ω r, Y ω)
/-- Joint test including the full energy. -/
def test (s : ℝ) (n k : ℕ) (g : Record k → ℝ) :=
  ∫ ω, evaluate s n k (Phi s n) g ω ∂law 3 s
/-- The same limiting paths supply the full energy. -/
def limit (θ K : ℝ) (k : ℕ) (z : Sticks × Noise) : Record k :=
  (limiting θ K k z, phiInf K z)
/-- Joint weak convergence including energy at all ranks. -/
def Simultaneous (s K : ℝ) :=
  ∀ k : ℕ, ∀ g : Record k →ᵇ ℝ, Tendsto (fun n => test s n k g) atTop
    (𝓝 (∫ z, g (limit (theta 3 s) K k z) ∂target))

/-- Decreasing random masses. -/
def weights (z : Sticks × Noise) := pd z.1
/-- Masses and their independent noise. -/
def components (z : Sticks × Noise) := (weights z,z.2)
/-- Continuous paths at all ranks. -/
abbrev All := ℕ → Trajectory
/-- Path sequence from masses and noise. -/
def draw (K : ℝ) (z : (ℕ → ℝ) × Noise) : All := bridge K z.1 z.2
/-- Path sequence on the target probability space. -/
def paths (K : ℝ) := draw K ∘ components
/-- Limiting observations from prescribed masses and noise. -/
def showRecord (θ K : ℝ) (k : ℕ) (z : (ℕ → ℝ) × Noise) : Record k :=
  (fun i => (θ * z.1 i.val, draw K z i.val), ∑' i, (draw K z i 1 0)^2)

/-- Evaluate the specified coordinate. -/
def coord (i : ℕ) (u : unitInterval) (d : Fin 3) (x : All) := x i u d
/-- Coordinate process on path sequences. -/
def process (a : ℕ × unitInterval × Fin 3) := coord a.1 a.2.1 a.2.2
/-- Gaussianity, zero means, covariance and endpoint cancellation. -/
def Centered (K : ℝ) (p : ℕ → ℝ) (μ : Measure All) : Prop :=
  IsGaussianProcess process μ ∧
  (∀ i u d, (∫ x, coord i u d x ∂μ) = 0) ∧
  (∀ i j u v d e, covariance (coord i u d) (coord j v e) μ = cov K p i j u v d e) ∧
  ∀ᵐ x ∂μ, Tendsto (fun k => ∑ i ∈ range k, x i 1) atTop (𝓝 0)
/-- Regular conditional laws given the decreasing masses. -/
def GivenLaw (θ K : ℝ) : Prop :=
  target.map weights = PD1 ∧
  ∀ᵐ p ∂PD1, Centered K p (condDistrib (paths K) weights target p) ∧
    condDistrib (paths K) weights target p = wiener.map (bridge K p) ∧
    ∀ k, condDistrib (limit θ K k) weights target p =
      wiener.map (fun w => showRecord θ K k (p,w))

namespace Pinned
/-- Path after subtracting its linear endpoint trend. -/
def residual (x : All) (i : ℕ) : Trajectory where
  toFun u d := x i u d - (u:ℝ) * x i 1 d
  continuous_toFun := by
    apply continuous_pi
    intro d
    fun_prop
/-- All three-dimensional endpoints. -/
def endpoints (x : All) (i : ℕ) := x i 1

/-- Independent centered Gaussian bridges with the indicated time scales. -/
def Bridges (K : ℝ) (p : ℕ → ℝ) (ν : Measure All) : Prop :=
  IsGaussianProcess process ν ∧
  (∀ i u d, (∫ x, coord i u d x ∂ν) = 0) ∧
  (∀ i j u v d e, covariance (coord i u d) (coord j v e) ν =
    if i = j ∧ d = e then K * p i * (min (u:ℝ) (v:ℝ) - (u:ℝ)*v) else 0) ∧
  iIndepFun (fun i (x : All) => x i) ν

/-- Residuals factor over ranks even given the endpoint sequence. -/
def AtMass (K : ℝ) (p : ℕ → ℝ) (μ : Measure All) [IsFiniteMeasure μ] : Prop :=
  IndepFun residual endpoints μ ∧ iIndepFun (fun i x => residual x i) μ ∧
  ∀ᵐ w ∂μ.map endpoints,
    condDistrib residual endpoints μ w =
      Measure.infinitePi (fun i => μ.map (fun x => residual x i)) ∧
    Bridges K p (condDistrib residual endpoints μ w) ∧
    ∀ᵐ x ∂condDistrib residual endpoints μ w, ∀ i : ℕ, x i 0 = 0 ∧ x i 1 = 0
/-- Conditional bridge decomposition at almost every mass sequence. -/
def Split (K : ℝ) : Prop :=
  ∀ᵐ p ∂PD1, AtMass K p (condDistrib (paths K) weights target p)
end Pinned
end Together

/-! ## Three-axis diffusion and short cycles -/

/-- Coordinate d after k frozen periods from zero. -/
def latX (s : ℝ) (k : ℕ) (d : Fin 3) (ω : Ω) := ((lattice s ω)^[k] 0 d : ℝ)
namespace Isotropy
/-- Lattice law conditioned on the infinite-cycle event. -/
def onInfinite (s : ℝ) := ProbabilityTheory.cond (law 3 s) (infiniteOrigin s)
/-- Isotropic conditional diffusion rate and finite-period moments. -/
def Rate (s K : ℝ) : Prop :=
  IsProbabilityMeasure (onInfinite s) ∧
  (∀ᵐ ω ∂onInfinite s, InfiniteAt (lattice s ω) 0) ∧
  (∀ k (r : ℕ) d, Integrable (fun ω => latX s k d ω ^ r) (onInfinite s)) ∧
  (∀ k d, (∫ ω, latX s k d ω ∂onInfinite s) = 0) ∧
  ∃ κ : ℝ, 0 < κ ∧ K = theta 3 s * κ ∧
    (∀ d, Tendsto (fun k => variance (latX s k d) (onInfinite s) / k) atTop (𝓝 κ)) ∧
    ∀ d e, Tendsto (fun k =>
      covariance (latX s k d) (latX s k e) (onInfinite s) / k) atTop
        (𝓝 (if d = e then κ else 0))
end Isotropy

namespace SmallCycles
/-- Sum of squared single-cycle energies up to length t. -/
def fourth (s : ℝ) (n t : ℕ) (ω : Ω) : ℝ :=
  ∑ C ∈ (loops s n ω).filter (fun C => C.card ≤ t), energy s n ω C ^ 2
/-- Vanishing first, second, mixed and diagonal moments and second-moment loss. -/
def Negligible (s : ℝ) (M : ℕ → ℕ) : Prop :=
  Tendsto (fun n => ∫ ω, shortEnergy s n (M n) ω ∂law 3 s) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ ω, shortEnergy s n (M n) ω ^ 2 ∂law 3 s) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ ω, shortEnergy s n (M n) ω * Phi s n ω ∂law 3 s) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ ω, fourth s n (M n) ω ∂law 3 s) atTop (𝓝 0) ∧
  Tendsto (fun n => (∫ ω, Phi s n ω ^ 2 ∂law 3 s) -
      ∫ ω, (Phi s n ω - shortEnergy s n (M n) ω) ^ 2 ∂law 3 s) atTop (𝓝 0)
end SmallCycles

/-! ## Main theorem -/

/-- For large fixed s, size fractions and trajectories converge jointly with total winding
energy. The coefficient is unique, the conditional residuals are independent bridges,
and cycles below any subvolume cutoff have negligible winding moments. -/
theorem ranked_paths_and_winding :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ K : ℝ, Conclusions s K ∧ (∀ K' : ℝ, Physical s K' → K' = K) ∧
        Ranked s ∧ RankedEnds s K ∧ NoMiddle s ∧ FiniteWindow s ∧
        Together.Simultaneous s K ∧ Together.GivenLaw (theta 3 s) K ∧
        Isotropy.Rate s K ∧ Together.Pinned.Split K ∧
        ∀ M : ℕ → ℕ, Tendsto (fun n => (M n:ℝ)/V n) atTop (𝓝 0) →
          SmallCycles.Negligible s M := by
  sorry

end Interchange3D
