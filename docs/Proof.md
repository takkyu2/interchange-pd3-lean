# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Research specification](../Specification.lean) · [Proofs](../Solution.lean) ·
[Verification](Verification.md)

This document summarizes the mathematical architecture of the proof of
[`Interchange3D.ranked_paths_and_winding`](../Challenge.lean#L611) across the
87 adapted `Toth34/` modules and the 1,175 new `PD3/` modules. Unless noted
otherwise, declarations live inside the `PD3` namespace and physical torus side
lengths are indexed by $L = n + 3$ ($n \in \mathbb{N}$) with volume $V = L^3$.

## 1. Clocks, lifted orbits, mass identification, and $\mathrm{PD}(1)$ ranks

1. **Baseline existence and frozen-history iteration.**
   [`Upstream.lean`](../Upstream.lean#L36) imports `Toth34.three_dimensions`,
   supplying `Construction 3 s`, $\theta(3, s) > 0$, and a positive lower limit
   for the finite-torus pair probability at every fixed $s \ge s_0 > 0$. On the
   periodic torus of side $L = n + 3$, every bond swap records its signed unit
   displacement including seam crossings (`PD3/Lift.lean`), and `PD3/WordSeries.lean`
   iterates the **same** one-period chronological edge word without resampling
   clocks on subsequent periods. Because successive periods reuse one frozen
   word, one-leg moment generating functions (`PD3/OneLeg.lean`,
   `PD3/Travel.lean`) cannot be multiplied independently across steps.
2. **Torus observables and rooting.**
   `PD3/Lift.lean` proves congruence of lifted sums, integer winding
   $L W_C = D_C$, and exact total-displacement cancellation $\sum_C D_C = 0$.
   `PD3/Rank.lean`, `PD3/Paths.lean`, `PD3/Roots.lean`, and `PD3/RankEnd.lean`
   define the tie-broken decreasing cycle order, independent uniform roots
   conditional on clocks, linearly interpolated continuous paths in
   $C([0, 1], \mathbb{R}^3)$ with the uniform topology, normalized endpoints
   `terminal`, and the rank-sum identity $\Phi_L = \sum_i \mathrm{terminal}_{i,0}^2$.
3. **Sparse pin avoidance and mass identification.**
   To control growing families of short cycles and partially revealed arcs,
   `PD3/Macro.lean`, [`PD3/SparseClock.lean`](../PD3/SparseClock.lean#L77), and
   [`PD3/ArcCover.lean`](../PD3/ArcCover.lean#L58) extend the baseline finite-pin
   avoidance inequalities uniformly over growing deterministic sparse sets and
   post-observation arc choices. Combining conditional return bounds
   ([`PD3/ReturnTest.lean`](../PD3/ReturnTest.lean#L25)) with local coupling to
   the infinite lattice establishes
   [`PD3/MassIdentification.lean`](../PD3/MassIdentification.lean#L101): the
   mesoscopic mass in $(k, L^2]$ vanishes as $L \to \infty$ then $k \to \infty$
   (`NoMiddle`), and the unrounded moving scale
   $N_m = L^2 + \mathbb{E}[\sum_{\lvert C\rvert > L^2} \lvert C\rvert]$ satisfies
   $N_m / V \to \theta(3, s)$.
4. **Marked-cycle switching and $\mathrm{PD}(1)$ convergence.**
   Sampling a fixed finite tuple of uniform marks with replacement,
   `Marks.order_limit` determines the limiting probability of every prescribed
   cyclic permutation among macroscopic marks. `Ewens.matching`
   (`PD3/MatchedMoments.lean`) matches all mixed power sums of degrees $\ge 2$
   with those of $\theta \cdot \mathrm{PD}(1)$ on the ordered simplex
   $\lbrace x_0 \ge x_1 \ge \cdots \ge 0,\ \sum_i x_i \le 1\rbrace$ (allowing
   microscopic mass $1 - \theta$ to remain outside the top ranks).
   `PD3/Approximate.lean` and [`PD3/Passage.lean`](../PD3/Passage.lean#L114)
   (`ranked_and_mass`) deduce finite-rank weak convergence `Ranked s` together
   with `PairLimit s` ($\mathrm{pairProb} \to \theta^2/2$), `MassLimit s`, and
   `NoMiddle s`.

## 2. Exposure identities, switching perturbations, and exact windows

1. **Exposure-conditioned current identities and polylogarithmic moments.**
   [`PD3/Exposure.lean`](../PD3/Exposure.lean#L22) (`Current.exposure_identity`)
   and [`PD3/FreshEnergy.lean`](../PD3/FreshEnergy.lean#L113) (`Current.pin_current`)
   prove exact finite-circuit energy identities after conditioning only on the
   gates touching revealed unmarked cycles, avoiding any replacement of
   unrevealed gates by unconditioned marginals. Together with one-pin deletion
   comparisons and two-arc estimates
   ([`PD3/CrossPhysical.lean`](../PD3/CrossPhysical.lean#L29)), these yield
   polylogarithmic upper bounds in $L$ for all fixed integer moments of
   $\Phi_L$ and marked arc energies, as well as polylogarithmic-cutoff short-arc
   and rank-tail bounds ([`PD3/ShortCrest.lean`](../PD3/ShortCrest.lean#L120),
   `Solution.lean` `winding_estimates`).
2. **Switching receipt tracking and finite-volume windows.**
   Exchanging two mark connections also perturbs the incoming arc displacement
   data. [`PD3/Receipt.lean`](../PD3/Receipt.lean#L59) tracks displacements at
   the receiving mark, and
   [`PD3/PhysicalShuffle.lean`](../PD3/PhysicalShuffle.lean#L73) together with
   [`PD3/SnapMix.lean`](../PD3/SnapMix.lean#L101) control the expectation error
   between the physical clock process and uniform reordering of active marks on
   bounded Lipschitz tests without assuming conditional uniformity given fixed
   arc vectors. Under uniform reordering of active marks with incoming
   displacements $y_i$, setting $Z = \sum y_i^2$ and $T = \sum y_i$, the
   expected shuffled winding energy equals $(Z + T^2)/2$, and
   [`PD3/AffineWindow.lean`](../PD3/AffineWindow.lean#L23) carries this tilt
   term into the window formula. Bounding the expected number of winding cycles
   by a polylogarithm via slab-return bounds (`PD3/CountSlow.lean`) eliminates
   the signed tilt $T^2$ (`Marks.tilt_negligible`), establishing
   [`PD3/FiniteWindow.lean`](../PD3/FiniteWindow.lean#L80): for every fixed
   $0 < a \le b < 1$ and every $r \in \mathbb{N}$,
   ```math
   (\log L)^r \left(\mathbb{E}\!\sum_{a \le \lvert C\rvert/N_m \le b} \frac{D_{C,0}^2}{V}
   - (2\mathbb{E}[\Phi_L])\bigl((b - a) - (b^2 - a^2)/2\bigr)\right) \longrightarrow 0.
   ```
3. **Quartic reordering identity and variance transfer.**
   In [`PD3/OrderQuartic.lean`](../PD3/OrderQuartic.lean#L75) (`Marks.second_energy`),
   averaging the squared shuffled winding energy $M^2$ over uniform
   permutations of any finite active set $S$ (including $\lvert S\rvert \in \lbrace 0, 1\rbrace$)
   yields the exact identity
   ```math
   24\,\mathbb{E}_{\sigma}[M^2]
   = 13 Z^2 + 7 T^4 + 14 Z T^2 - 8 T \sum_{i \in S} y_i^3 - 2 \sum_{i \in S} y_i^4.
   ```
   Transferring this identity to the physical clock law gives the unconditional
   fluctuation lower bound
   $(\log L)^r\bigl(7 c_L^2 - 24\mathrm{Var}(\Phi_L)\bigr) < \varepsilon$
   (with $c_L = 2\mathbb{E}[\Phi_L]$) and identifies the excess
   $24\mathrm{Var}(\Phi_L) - 7 c_L^2$ with $13\,\mathbb{E}[(Z_p - c_L)^2]$ for
   independent Bernoulli pins of rate $p = \lceil (\log L)^q \rceil / V$
   (`Solution.lean` `winding_variance_transfer`, `independent_pins`). In
   particular, `WindingLimit s K` is equivalent to $L^2$ concentration
   `BernConcentration s K` of the single-axis pin energy $Z_p$ around $K$
   ([`PD3/AxisClosure.lean`](../PD3/AxisClosure.lean#L45)).

## 3. Three-dimensional path reduction to two pin directions

1. **Stein permutation Gaussian approximation and empirical Fourier law.**
   For any finite zero-sum matrix $c_{ij}$ with $\lvert c_{ij}\rvert \le R$ and
   uniform permutation $\sigma$,
   [`PD3/PermStein.lean`](../PD3/PermStein.lean#L50) and
   [`PD3/PermFourth.lean`](../PD3/PermFourth.lean#L54) prove a phase-uniform
   characteristic-function bound
   $\lvert \mathbb{E}[\cos(X + b)] - e^{-v/2}\cos b\rvert \le 12 R v$ and the
   fourth-moment bound $\mathbb{E}[X^4] \le v(6v + 624 R^2)$ where
   $v = \mathbb{E}[X^2]$. Applying this to the active incoming 3D arc vectors
   $y_l \in \mathbb{R}^3$ gives an unconditional Fourier comparison on ranked
   mark blocks ([`PD3/EmpiricalLaw.lean`](../PD3/EmpiricalLaw.lean#L58)).
2. **Transfer to physical ranks and single-cycle Gram detection.**
   Strict ordering of $\mathrm{PD}(1)$ (`PD3/Separation.lean`) ensures that
   with high probability the top $k$ physical cycles are well separated, so a
   batch of $m = \lceil (\log L)^q\rceil$ marks resolves the exact physical
   rank buckets and recovers the true endpoints `terminal`
   ([`PD3/MixtureLimit.lean`](../PD3/MixtureLimit.lean#L71)). By Lévy's
   continuity theorem (`PD3/LevyCos.lean`) and a bounded cosine contrast on the
   single largest cycle combining directions $(1, 0, 0)$ and $(1, 1, 0)$,
   [`PD3/EndpointDetection.lean`](../PD3/EndpointDetection.lean#L30) proves
   that `RankedEnds s K` is equivalent to convergence in probability of the
   empirical $3 \times 3$ arc Gram matrix to $K I_3$.
3. **Uniform path tightness and two-direction pin equivalence.**
   [`PD3/PathShuffle.lean`](../PD3/PathShuffle.lean#L114) maps bounded
   Lipschitz path functionals of uniformly rooted physical trajectories onto
   shuffled step paths built from the incoming arc vectors. Finite-dimensional
   distributions follow immediately from the Gram limit, while uniform
   equicontinuity follows from a fourth-moment maximal inequality for nested
   subsets under uniform permutations
   ([`PD3/ShuffleCross.lean`](../PD3/ShuffleCross.lean#L74)) combined with an
   oscillation-penalized Lipschitz envelope
   ([`PD3/PathEnvelope.lean`](../PD3/PathEnvelope.lean#L62)). Consequently,
   [`PD3/PathUniform.lean`](../PD3/PathUniform.lean#L100) and
   [`PD3/PathClosure.lean`](../PD3/PathClosure.lean#L19) show
   `Joint s K ↔ RankedEnds s K`, and
   [`PD3/PinTwo.lean`](../PD3/PinTwo.lean#L54) reduces `Joint s K ∧ WindingLimit s K`
   to simultaneous $L^2$ concentration of the Bernoulli pin-arc energy along the
   two directions $e_0 = (1, 0, 0)$ and $e_0 + e_1 = (1, 1, 0)$:
   ```math
   \mathbb{E}\bigl[(Z_p(e_0) - K)^2 + (Z_p(e_0 + e_1) - 2K)^2\bigr] \longrightarrow 0.
   ```

## 4. Diffusive bounds, unmarked-current bands, and physical diffusivity

1. **Uniform positive lower bound and finite-return lattice comparison.**
   Using gate thinning, obstacle-avoiding spatial port maps (`PD3/PortBudget.lean`),
   and discrete Dirichlet energy lower bounds on shifted coordinates,
   [`PD3/ConductPositive.lean`](../PD3/ConductPositive.lean#L59) and
   [`PD3/ConductResults.lean`](../PD3/ConductResults.lean#L19) prove a common
   strictly positive lower bound for $2\mathbb{E}[\Phi_L]$, the Bernoulli pin
   energy at every density with $rV \ge (\log L)^q$, the wide-torus mean at
   $L = m^8 + 3$ with density $1/m$, and the geometric Abel average of the
   infinite-lattice variance. On $\mathbb{Z}^3$,
   [`PD3/PinCorrection.lean`](../PD3/PinCorrection.lean#L94) and
   [`PD3/PhysicalDiagonal.lean`](../PD3/PhysicalDiagonal.lean#L77) prove
   power-law decay of finite-return contributions and identify `Physical s K`
   with $K > 0$ and convergence of the wide-torus diagonal pin mean at
   $L = m^8 + 3$, density $1/m$, to $K$ (using the Tauberian theorem in
   `PD3/Tauber.lean`).
2. **Dyadic tent-band decay for unmarked-cycle currents.**
   To obtain upper bounds without logarithmic losses,
   [`PD3/BandPhysical.lean`](../PD3/BandPhysical.lean#L23) and
   [`PD3/BandDecay.lean`](../PD3/BandDecay.lean#L32) differentiate the
   discounted resolvent trace of the unmarked-cycle current in the discount
   parameter $r$, control the short-time trace by localizing patches and
   applying a discrete maximum principle, and remove auxiliary deterministic
   pins via shift invariance
   ([`PD3/BandPlain.lean`](../PD3/BandPlain.lean#L46)). This proves that
   polynomially weighted dyadic tent-average energies
   $\sum_i (i + 1)^k A_i / V$ are uniformly bounded and have uniformly
   vanishing high-scale tails across the full admissible pin-density region.
3. **Spatial current pairing and two-sided diffusive variance.**
   [`PD3/PortPair.lean`](../PD3/PortPair.lean#L44) pairs the unmarked-cycle
   current against obstacle-avoiding test functions $f \circ \psi$ with error
   controlled by the Dirichlet energy of $f$ times a dyadic tail coefficient.
   Passing the time mesh to zero establishes a uniform upper bound on the
   expected pin-arc energy across admissible densities and yields two-sided
   diffusive bounds $c j \le \mathrm{varInfinite}(s, j) \le C j$ for all
   $j \in \mathbb{N}$
   ([`PD3/PortDiffusive.lean`](../PD3/PortDiffusive.lean#L62)).
4. **Local harmonic corrector comparison and identification of $K$.**
   [`PD3/HarmonicHuber.lean`](../PD3/HarmonicHuber.lean#L59) and
   [`PD3/HarmonicAverage.lean`](../PD3/HarmonicAverage.lean#L82) prove an
   interior gradient-clipping energy estimate for local corrector potentials on
   three-dimensional boxes using the Huber truncation
   $H_{dr}(x) - d H_r(x)$. Pairing two experiments of different side lengths
   and pin densities at a common uniform root with a balanced sign weight $W$,
   [`PD3/PoolProfile.lean`](../PD3/PoolProfile.lean#L63) establishes sublinear
   conditional potential differences, and
   [`PD3/MatchSelect.lean`](../PD3/MatchSelect.lean#L65) deduces small inner-box
   $L^1$ mixed gradients across matched local candidate/firing windows.
   Smoothing the local energy density with a doubled tent operator $P^2$
   proves that the expected pin-arc energy is Cauchy across all admissible
   volume-density pairs (`RateCauchy`), yielding a single positive limit $K > 0$
   uniform over densities ([`PD3/MatchLimit.lean`](../PD3/MatchLimit.lean#L82))
   that simultaneously satisfies `Physical s K`, $2\mathbb{E}[\Phi_L] \to K$,
   and `WindowLimit s K`
   ([`PD3/MatchPhysical.lean`](../PD3/MatchPhysical.lean#L50)).

## 5. Mean-square concentration along axis and diagonal directions

1. **Reference-energy concentration and unmarked mixed-moment upper bound.**
   Replacing the sign $\tau$ in the two-volume comparison by an arbitrary
   translation-invariant bounded zero-mean test $f$ yields $L^1$ concentration
   of the normalized reference energy density $F = G/V$ around $K$
   ([`PD3/TagConcentration.lean`](../PD3/TagConcentration.lean#L64)), while
   truncating rare high-degree obstacles gives a fourth-moment-bounded
   approximation $0 \le g \le F$ with $\mathbb{E}\lvert F - g\rvert \le 1/w(L)$
   ([`PD3/PriceTest.lean`](../PD3/PriceTest.lean#L113)). Exposing only the
   unmarked cycles and their incident gates (so the aggregate unmarked
   displacement $H = \rho (\sum_{C \cap P = \varnothing} D_{C,0})^2$ is
   measurable) produces the Poisson mixed-moment upper bound
   ([`PD3/PricePoisson.lean`](../PD3/PricePoisson.lean#L49)):
   ```math
   \mathbb{E}[H Z] \le K\,\mathbb{E}[H] + \varepsilon\bigl(\mathbb{E}[H^2] + 1\bigr).
   ```
2. **Two-stage coarse/fine pin lower bound and axial concentration.**
   Superimposing a finer mark sample on the coarse Bernoulli pins of expected
   count $m = \lceil (\log L)^q \rceil$, `PD3/Marks.Coarse`
   ([`PD3/CoarseScore.lean`](../PD3/CoarseScore.lean#L106),
   [`PD3/CoarseIncidence.lean`](../PD3/CoarseIncidence.lean#L71)) evaluates
   arrival probabilities under a uniform auxiliary permutation of the fine
   active set while keeping signed cancellation of $T(U)$ intact, proving for
   $A = \theta H$ and every $0 < t \le 10^{-7}$ that
   ```math
   \mathbb{E}\!\left[(A - K)(Y - K) - t(A^2 + 1) - \frac{1}{8}(Y - K)^2\right]
   \ge -10^7 t(1 + K^2) - \varepsilon.
   ```
   Combining this lower bound with the mixed-moment upper bound and
   $\mathbb{E}[Y] \to K$ forces $\mathbb{E}[(Y - K)^2] \to 0$
   ([`PD3/CoarseVariance.lean`](../PD3/CoarseVariance.lean#L97)), closing
   `WindingLimit s K`.
3. **Diagonal-axis concentration and closure of `Conclusions`.**
   Reflecting the second coordinate around the box center (`PD3/SkewReversal.lean`)
   cancels the cross-axis expectation at every finite side length (even or odd),
   giving $\mathbb{E}[Z(e_0 + e_1)] = 2\mathbb{E}[Z(e_0)]$. Extending the local
   harmonic approximation to mixed-axis currents
   ([`PD3/BlendApprox.lean`](../PD3/BlendApprox.lean#L114)) and repeating the
   mixed-moment upper bound ([`PD3/SkewUpper.lean`](../PD3/SkewUpper.lean#L102))
   together with the two-stage lower bound establishes $L^2$ concentration of
   $Z(e_0 + e_1)$ around $2K$
   ([`PD3/SkewClosure.lean`](../PD3/SkewClosure.lean#L38)), closing
   `Conclusions s K` and `PD3.three_dimensional_joint`.

## 6. Simultaneous law, conditional bridges, isotropy, and short cycles

1. **Simultaneous convergence with $\Phi_L$.**
   [`PD3/JointTail.lean`](../PD3/JointTail.lean#L62) and
   [`PD3/JointFinal.lean`](../PD3/JointFinal.lean#L49) approximate $\Phi_L$ by
   its rank $m$ truncation $`\sum_{i < m} \mathrm{terminal}_{i,0}^2`$ (a
   continuous function of the top $k + m$ trajectories), transfer bounded
   Lipschitz tests via `WindingTail` and dominated convergence on the target
   space, and recover weak convergence on all bounded continuous functions of
   `Record k = Observation k × ℝ`.
2. **Regular conditional distributions and Brownian bridge factorization.**
   [`PD3/Sticks.lean`](../PD3/Sticks.lean#L30),
   [`PD3/Noise.lean`](../PD3/Noise.lean#L37),
   [`PD3/Wiener.lean`](../PD3/Wiener.lean#L54),
   [`PD3/TargetLaw.lean`](../PD3/TargetLaw.lean#L23), and
   [`PD3/LimitLaw.lean`](../PD3/LimitLaw.lean#L77) construct the limiting law
   and verify its Gaussian covariance and winding moments ($K/2$ and $7K^2/24$).
   Disintegrating the product measure `PD1.prod wiener` identifies `condDistrib`
   given $p$ ([`PD3/JointGiven.lean`](../PD3/JointGiven.lean#L89),
   [`PD3/JointConditional.lean`](../PD3/JointConditional.lean#L97)). For
   `PD1`-a.e. $p$, [`PD3/PinnedGaussian.lean`](../PD3/PinnedGaussian.lean#L75),
   [`PD3/PinnedIndependence.lean`](../PD3/PinnedIndependence.lean#L57), and
   [`PD3/PinnedConclusion.lean`](../PD3/PinnedConclusion.lean#L54) verify that
   the detrended residuals $R_i(u) = X_i(u) - u X_i(1)$ have zero covariance
   with all endpoints $X_j(1)$ and covariance
   $\delta_{i,j}\delta_{d,e} K p_i (\min(u, v) - uv)$ with each other; by
   Gaussian uncorrelation-implies-independence on evaluation-generated Borel
   $\sigma$-algebras, the residuals are independent of the endpoints and factor
   into an infinite product of centered 3D Brownian bridges vanishing at
   $u = 0, 1$.
3. **Three-axis lattice isotropy.**
   [`PD3/LatticeSymmetry.lean`](../PD3/LatticeSymmetry.lean#L49) transfers
   axis permutations and origin-preserving single-axis reflections (along odd
   side lengths $2n + 3$) to the stabilized infinite-lattice permutation law,
   and [`PD3/LatticeConditional.lean`](../PD3/LatticeConditional.lean#L120)
   proves finiteness of all polynomial moments, zero means, and isotropic
   conditional covariance rate $\kappa I_3$ on `onInfinite s`.
4. **Subvolume short-cycle negligibility.**
   [`PD3/ShortLimit.lean`](../PD3/ShortLimit.lean#L34) and
   [`PD3/ShortMoments.lean`](../PD3/ShortMoments.lean#L80) deduce
   `SmallCycles.Negligible s M` directly from `Conclusions s K` for every
   deterministic cutoff $M(n) = o(V_n)$: fixing $0 < a < 1/2$, cycles of length
   $\le M(n)$ eventually lie disjoint from the window $[a, 1 - a]$ since
   $N_m / V \to \theta > 0$, forcing $\limsup \mathbb{E}[A_n] \le K a \to 0$;
   then $`A_n \Phi_L \le R A_n + \Phi_L^2 \mathbf{1}_{\lbrace \Phi_L > R\rbrace}`$
   with `SquareUI` yields $\mathbb{E}[A_n \Phi_L] \to 0$, which dominates
   $A_n^2$, the fourth-order diagonal sum $`\sum_{\lvert C\rvert \le M(n)} D_{C,0}^4/V_n^2`$,
   and the second-moment loss $`\mathbb{E}[\Phi_L^2] - \mathbb{E}[(\Phi_L - A_n)^2]`$.
5. **Independent Challenge transfer.**
   At the bottom of [`Solution.lean`](../Solution.lean#L558),
   `Interchange3D.wordLift_eq`, `pick_eq`, `roots_eq`, `test_eq`, `record_eq`,
   `conclusions_iff`, `simultaneous_iff`, and `negligible_iff` bridge the
   Mathlib-only vocabulary of [`Challenge.lean`](../Challenge.lean) (mirrored in
   [`PD3/PalomarStatement.lean`](../PD3/PalomarStatement.lean)) to
   `PD3.three_dimensional_with_tails`, proving
   [`Interchange3D.ranked_paths_and_winding`](../Solution.lean#L657).
