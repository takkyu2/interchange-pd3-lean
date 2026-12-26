# Poisson–Dirichlet Cycles and Coupled Brownian Winding in Three-Dimensional Random Interchange

Consider the unweighted nearest-neighbor random interchange process (random
stirring) on the three-dimensional cubic torus $(\mathbb{Z}/L\mathbb{Z})^3$ of
integer side length $L = n + 3$ ($n \in \mathbb{N}$) and volume $V = L^3$,
starting from the identity permutation. Every undirected nearest-neighbor bond
carries an independent rate-one Poisson clock, each ring exchanges the labels
at its two endpoints, and every permutation cycle has weight one. At a fixed
real time $s > 0$, freeze both the realized permutation and the complete
chronological clock record on $[0, s]$, and traverse every cycle by iterating
that **same** frozen history without resampling clocks.

At every sufficiently large fixed real time $s \ge s_0 > 0$, the macroscopic
cycle-length fractions, their uniformly rooted continuous three-dimensional
lifted trajectories, and the total winding energy summed over all cycles obey a
simultaneous scaling limit governed by a single positive physical diffusivity
$K = \theta \kappa > 0$:

```math
\left(\bigl(j_i / V,\, X_{L,i}\bigr)_{0 \le i < k},\; \Phi_L\right)
\ \Longrightarrow\
\left(\bigl(\theta p_i,\, X_i\bigr)_{0 \le i < k},\; \sum_{i \ge 0} X_{i,0}(1)^2\right)
\qquad (L = n + 3 \to \infty).
```

Here $`\theta = \mathbb{P}_{\mathbb{Z}^3, s}(\forall m \ge 1,\, \pi_s^m(0) \ne 0) > 0`$
is the infinite-cycle density at the origin on $\mathbb{Z}^3$, $p = (p_0 \ge p_1 \ge \cdots)$
is the Poisson–Dirichlet $\mathrm{PD}(1)$ sequence obtained by ranking
independent uniform stick-breaking pieces, $`X_{L,i}(u) = S_i(u j_i)/\sqrt{V}`$ ($u \in [0, 1]$) is the rescaled
linearly interpolated lifted trajectory of the $i$-th largest cycle (where
$S_i$ accumulates lifted one-period steps from an independent uniform root) in
the uniform topology, and $`\Phi_L = \sum_C D_{C,0}^2 / V`$ sums the squared
first-axis lifted cycle displacements over **all** cycles. Conditionally on
$p$, the limit paths $(X_i)_{i \ge 0}$ are the rescaled increments
$`X_i(u) = \sqrt{K}\bigl(\widetilde{B}(o_i + p_i u) - \widetilde{B}(o_i)\bigr)`$
of a single independent three-dimensional Brownian bridge
$\widetilde{B}(t) = B(t) - t B(1)$ on $[0, 1]$ sliced into the $\mathrm{PD}(1)$
intervals $[o_i, o_i + p_i]$: they form a centered three-dimensional Gaussian
process with covariance

```math
\mathrm{Cov}\bigl(X_{i,d}(u),\, X_{j,e}(v) \mid p\bigr)
  = \delta_{d,e}\, K \bigl(\delta_{i,j}\, p_i \min(u, v) - p_i p_j u v\bigr),
```

exact endpoint cancellation $\sum_{i \ge 0} X_i(1) = 0$ almost surely, and
conditionally independent three-dimensional Brownian bridges
$X_i(u) - u X_i(1)$ of covariance
$K p_i (\min(u, v) - u v) I_3$ once both $p$ and the endpoint sequence are
conditioned on. Simultaneously, $\mathbb{E}[\Phi_L] \to K/2$,
$\mathrm{Var}(\Phi_L) \to 7K^2/24$ (universal fluctuation ratio $7/6$), every
fixed-width interior window obeys the linear mean winding-energy density
$K(1 - x)$, every deterministic subvolume length cutoff $M(L) = o(V)$
contributes negligibly through second order in energy (fourth order in winding
displacement), and the same constant $K = \theta\kappa$
equals $\theta$ times the isotropic conditional diffusion rate $\kappa > 0$ per
period on $\mathbb{Z}^3$.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Attribution](NOTICE.md) ·
[Citation](CITATION.cff)

## Verified theorem of record

[comparator.json](comparator.json) selects the single hypothesis-free theorem
[`Interchange3D.ranked_paths_and_winding`](Challenge.lean#L611), proved at
[`Solution.lean`](Solution.lean#L657). [`Challenge.lean`](Challenge.lean)
(621 physical lines, 31,145 bytes) imports only 29 pinned `Mathlib` submodules
and places one intentional `by sorry` placeholder at line 611.
[`Solution.lean`](Solution.lean) imports the mirrored definitions from
[`PD3/PalomarStatement.lean`](PD3/PalomarStatement.lean) (never importing
`Challenge.lean`), proves equivalence with the research specification
[`Specification.lean`](Specification.lean), and establishes all conclusions
from first principles using only Lean's three standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`). An external consumer check
[`scripts/PalomarCheck.lean`](scripts/PalomarCheck.lean) instantiates
`Interchange3D.ranked_paths_and_winding` directly and recovers
`PD3.StrongTheorem`.

The theorem guarantees a finite threshold $s_0 > 0$ such that for **every real**
$s \ge s_0$ there exists a **unique** positive coefficient $K > 0$ satisfying
all of the following conjuncts simultaneously along all integer side lengths
$L = n + 3 \to \infty$:

| Conjunct in `Challenge.lean` | Mathematical content | Entry point |
| --- | --- | --- |
| [`Construction 3 s`](Challenge.lean#L159) | `law 3 s` is a probability measure; every coordinate $\omega \mapsto \pi_s(\omega)(x)$ is measurable; almost surely $\pi_s$ is bijective and every finite iterate of the torus map stabilizes pointwise to $\pi_s^m(x)$. | [`Upstream.lean`](Upstream.lean#L12) |
| [`Physical s K`](Challenge.lean#L406) & uniqueness | $\theta(3, s) > 0$, $K > 0$, integrability of first and second lattice moments on the infinite-cycle event, and unique $K = \theta \kappa$ where $\mathrm{varInfinite}(s, k)/k \to \kappa > 0$. | [`PD3/MatchPhysical.lean`](PD3/MatchPhysical.lean#L37) |
| [`Isotropy.Rate s K`](Challenge.lean#L580) | On `onInfinite s = cond (law 3 s) (infiniteOrigin s)`, all finite-period polynomial moments exist, all axis means vanish, and $`\mathrm{Cov}(\pi_s^k(0)_d, \pi_s^k(0)_e)/k \to \delta_{d,e}\kappa`$ for all $d, e \in \lbrace 0, 1, 2\rbrace$. | [`PD3/LatticeConditional.lean`](PD3/LatticeConditional.lean#L120) |
| [`LimitLaw K`](Challenge.lean#L421) | `PD1`, `wiener`, and `target = sticks.prod wiener` are probability measures; `pd` is measurable, nonnegative, antitone, and sums to $1$ a.s.; `GaussianDescription K` holds; `phiInf K` is square-integrable with mean $K/2$ and variance $7K^2/24$. | [`PD3/LimitLaw.lean`](PD3/LimitLaw.lean#L77) |
| [`Ranked s`](Challenge.lean#L435), [`RankedEnds s K`](Challenge.lean#L440), [`Joint s K`](Challenge.lean#L431) | Finite-rank weak convergence of cycle-volume fractions $`(j_i/V)_{i < k}`$ to $`(\theta p_i)_{i < k}`$, jointly with lifted 3D endpoints $`(D_i/\sqrt{V})_{i < k}`$ and uniformly rooted continuous 3D paths $`(X_{L,i})_{i < k}`$ in the uniform topology. | [`PD3/SkewClosure.lean`](PD3/SkewClosure.lean#L38) |
| [`Together.Simultaneous s K`](Challenge.lean#L503) | Joint weak convergence of $`((j_i/V, X_{L,i})_{i < k}, \Phi_L)`$ to $`((\theta p_i, X_i)_{i < k}, \sum_{i \ge 0} X_{i,0}(1)^2)`$ against every bounded continuous test function. | [`PD3/JointFinal.lean`](PD3/JointFinal.lean#L49) |
| [`Together.GivenLaw`](Challenge.lean#L532) | Disintegration of `target` by `weights = pd ∘ fst`: for `PD1`-a.e. $p$, the regular conditional law `condDistrib` of all paths (and of every finite record) equals the pushforward of `wiener` by `bridge K p` and satisfies `Centered K p`. | [`PD3/JointConditional.lean`](PD3/JointConditional.lean#L97) |
| [`Together.Pinned.Split K`](Challenge.lean#L567) | For `PD1`-a.e. $p$, under the conditional path law given $p$, the detrended residuals $R_i(u) = X_i(u) - u X_i(1)$ are independent of the endpoint sequence and independent across ranks, and given endpoints follow the product law of centered 3D Brownian bridges of covariance $K p_i(\min(u, v) - uv)I_3$ vanishing at $u = 0, 1$. | [`PD3/PinnedConclusion.lean`](PD3/PinnedConclusion.lean#L54) |
| [`WindingLimit s K`](Challenge.lean#L455) | Weak convergence $\Phi_L \Rightarrow \sum_{i \ge 0} X_{i,0}(1)^2$, $\mathbb{E}[\Phi_L] \to K/2$, $\mathrm{Var}(\Phi_L) \to 7K^2/24$, uniform integrability of $\Phi_L^2$ (`SquareUI`), and iterated mean-square rank-tail vanishing (`WindingTail`). | [`PD3/CoarseVariance.lean`](PD3/CoarseVariance.lean#L97) |
| [`PairLimit s`](Challenge.lean#L462), [`MassLimit s`](Challenge.lean#L464), [`NoMiddle s`](Challenge.lean#L213) | Two-point cycle-sharing probability $\mathrm{pairProb}(3, s, n) \to \theta^2/2$; moving scale $N_m / V \to \theta$ where $N_m = L^2 + \mathbb{E}[\sum_{\lvert C\rvert > L^2}\lvert C\rvert]$; vanishing mesoscopic mass in $(k, L^2]$ as $L \to \infty$ then $k \to \infty$. | [`PD3/Passage.lean`](PD3/Passage.lean#L114) |
| [`WindowLimit s K`](Challenge.lean#L469) & [`FiniteWindow s`](Challenge.lean#L473) | For every fixed $0 < a < b < 1$, $\mathbb{E}[\sum_{a \le \lvert C\rvert / N_m \le b} D_{C,0}^2 / V] \to K\bigl((b - a) - (b^2 - a^2)/2\bigr)$, and the same formula holds with $K$ replaced by $2\mathbb{E}[\Phi_L]$. | [`PD3/FiniteWindow.lean`](PD3/FiniteWindow.lean#L80) |
| [`SmallCycles.Negligible s M`](Challenge.lean#L597) | For every deterministic cutoff $M : \mathbb{N} \to \mathbb{N}$ with $M(n)/V_n \to 0$, setting $A_n = \sum_{\lvert C\rvert \le M(n)} D_{C,0}^2/V_n$, the expectations of $A_n$, $A_n^2$, $A_n \Phi_L$, $\sum_{\lvert C\rvert \le M(n)} D_{C,0}^4/V_n^2$, and $\Phi_L^2 - (\Phi_L - A_n)^2$ all converge to $0$. | [`PD3/ShortMoments.lean`](PD3/ShortMoments.lean#L80) |

## Reading the specification

All definitions in [`Challenge.lean`](Challenge.lean) are self-contained over
Mathlib and totalized explicitly so that Lean's kernel checks every expression
without implicit side conditions:

| Component | Definition and conventions |
| --- | --- |
| [Clock law and torus](Challenge.lean#L102) | The interval $[0, s]$ is partitioned into $\lceil 16s\rceil + 1$ equal slices; each undirected nearest-neighbor bond carries an independent Poisson count of mean $(s / \mathrm{pieces}(s))_+$ and independent uniform relative times on $[0, 1]$ (for $s \ge s_0 > 0$ the truncation is inactive). The centered integer box `sites 3 n` has side $L = n + 3 \ge 3$ and volume $V = L^3$, with periodic wraparound `nextCoord` and chronological swap composition `box`. |
| [Stabilization and lattice](Challenge.lean#L145) | `lattice s ω x` takes the eventual limit of `box s L ω x` as $L \to \infty$, falling back to $x$ on the null set where stabilization fails. `theta 3 s` is the probability that no positive iterate of `lattice s ω` returns to $0$. |
| [Lifted displacements and energy](Challenge.lean#L218) | Each ring across a bond $e = (x, d)$ shifts the label moving from $x$ to $\mathrm{endpoint}(n, e)$ by $+e_d$ and the reverse label by $-e_d$, tracking periodic seam crossings. Iterating the same one-period word gives `lift`, total cycle displacement $D_C = \sum_{x \in C} \mathrm{lift}(x)$, single-cycle energy $D_{C,0}^2 / V$, full energy $\Phi_L$, closed interior window sums `window`, and cutoff sums `shortEnergy`. |
| [Ranking, paths, and roots](Challenge.lean#L247) | Distinct cycles are ordered by decreasing length, breaking ties by `Encodable.encode`, with zero-based ranks `i : ℕ` padded by $\varnothing$ (giving zero length, zero path, and a uniform dummy root distribution `pick` that does not affect the zero path). Conditional on clocks, `roots` samples independent uniform starting vertices on the first $k$ cycles. `linearPath` linearly interpolates the lifted orbit over $j_i$ periods divided by $\sqrt{V}$ in `Trajectory = C(unitInterval, Fin 3 → ℝ)` with the compact-open (uniform) topology. |
| [Stick breaking and Brownian bridge](Challenge.lean#L313) | `sticks` draws i.i.d. uniform breaks on $[0, 1]$, `piece` forms the stick-breaking fractions, and `pd` ranks positive pieces in decreasing order (smaller index wins ties, zero-padded). `wiener` pushes forward Mathlib's Kolmogorov projective Brownian law via the dyadic continuous version `smooth` (defaulting to $0$ off a full-measure set). For each axis $d \in \lbrace 0, 1, 2\rbrace$, `bridge K p w i` takes the increment on the $i$-th subinterval of $[d, d + 1]$ of length $p_i$, subtracts $p_i u$ times the full increment on $[d, d + 1]$, and multiplies by $\sqrt{K}$. |

## Proof overview

The formal proof spans 1,265 proof modules (`Solution.lean`, `Specification.lean`,
`Upstream.lean`, 87 adapted modules in `Toth34/`, and 1,175 new modules in
`PD3/`) and proceeds in six major stages:

1. **Mass identification and $\mathrm{PD}(1)$ ranked lengths.** Building on
   `Toth34.three_dimensions` ($\theta > 0$ and positive macroscopic pair mass),
   return-time bounds and sparse simultaneous pin-avoidance estimates eliminate
   mesoscopic mass in $(k, L^2]$ (`NoMiddle`), yielding $N_m / V \to \theta$
   and $\mathrm{pairProb} \to \theta^2/2$. Sampling fixed finite tuples of
   independent uniform marks and switching their cycle order shows that all
   Ewens mixed power sums of degrees $\ge 2$ converge to those of $\theta\cdot\mathrm{PD}(1)$,
   giving finite-rank weak convergence (`Ranked`).
2. **Exact finite-volume windows and winding-moment reductions.** An
   exposure-conditioned pin-current identity separates unmarked cycles,
   single-pin cycles, and pin-to-pin arcs without resampling clocks on revisit,
   producing polylogarithmic bounds on all integer moments of $\Phi_L$ and
   controlling switching perturbations of incoming arc displacements. Under
   uniform reordering of active marks, exact quadratic and quartic
   combinatorial identities yield the finite-volume window law (`FiniteWindow`),
   the variance lower bound $24\mathrm{Var}(\Phi_L) \ge 7(2\mathbb{E}[\Phi_L])^2 - o(\log^{-r} L)$,
   and an exact equivalence between `WindingLimit s K` and mean-square
   concentration of the normalized squared pin-arc sum $Z_p$ at rate
   $p = \lceil (\log L)^q \rceil / V$.
3. **Reduction of 3D uniform path convergence to two pin directions.** Using
   Stein's method for finite permutation sums, rank separation under
   $\mathrm{PD}(1)$, single-cycle Fourier Gram detection, root rearrangement,
   and a fourth-moment maximal stopping inequality for shuffled nested prefixes,
   full joint uniform-topology path convergence (`Joint s K`) together with
   `WindingLimit s K` is proved equivalent to mean-square concentration of the
   same Bernoulli pin-arc energy along just two directions:
   $Z(e_0) \to K$ and $Z(e_0 + e_1) \to 2K$ in $L^2$.
4. **Two-sided diffusive bounds and physical diffusivity identification.**
   Resolving the unmarked-cycle current across dyadic tent scales via
   discounted Green functions, spatial port maps avoiding sparse obstacle trees,
   and a two-volume local harmonic corrector comparison proves that the
   expected pin-arc energy converges uniformly across pin densities from
   $(\log L)^q / V$ up to $1/m$ on $L = m^8 + 3$ to a common positive limit
   $K > 0$. A finite-return decay bound on $\mathbb{Z}^3$ coupled with a
   geometric-average Tauberian theorem identifies $K = \theta\kappa$ with the
   limiting conditional lattice variance per period.
5. **Mean-square concentration along axis and diagonal directions.** Combining
   an exposure-conditioned upper bound on the mixed moment $\mathbb{E}[H Z]$
   (where $H$ multiplies the squared aggregate displacement of unmarked cycles
   by the pin density) with a two-stage coarse/fine pin comparison lower bound
   proves $L^2$ concentration of $Z(e_0)$ around $K$. Extending the local
   harmonic approximation to mixed-axis currents and applying coordinate
   reflection symmetry yields $L^2$ concentration of $Z(e_0 + e_1)$ around $2K$,
   closing `Conclusions s K`.
6. **Simultaneous law, disintegrations, isotropy, and subvolume cutoffs.**
   Rank truncation couples `(Observation k, Phi_L)` in the same weak limit;
   product-measure disintegration identifies the regular conditional law given
   $p$ and orthogonalizes the detrended residuals into independent 3D Brownian
   bridges given $p$ and endpoints; lattice axis permutations and coordinate
   reflections establish full three-axis isotropy of the conditional diffusion
   rate; and combining `WindowLimit`, `MassLimit`, and `SquareUI` annihilates
   every deterministic subvolume cutoff $M(L) = o(V)$ through fourth order.

See [`docs/Proof.md`](docs/Proof.md) for a detailed module-by-module roadmap.

## Scope and background

The formalization establishes a finite, non-optimized threshold $s_0 > 0$
without asserting a sharp critical time $s_c$. Convergence is proved for every
fixed finite number of ranks $k$ jointly with the full winding energy $\Phi_L$
(plus `WindingTail`, `SquareUI`, `NoMiddle`, and `SmallCycles.Negligible`);
microscopic mass $1 - \theta$ can remain on finite cycles, so no $\ell^1$
convergence of the entire finite-volume cycle-fraction sequence is claimed.
Likewise, no claim is made for arbitrary higher mixed path moments at fixed
times, a uniform polynomial error rate in `WindowLimit`, or a signed two-cycle
window formula.

* **B. Tóth (1993)**, *Improved lower bound on the thermodynamic pressure of the
  spin 1/2 Heisenberg ferromagnet*, Lett. Math. Phys. **28**, 75–84
  ([DOI](https://doi.org/10.1007/BF00739568)).
* **O. Schramm (2005)**, *Compositions of random transpositions*, Israel J. Math.
  **147**, 221–243 ([DOI](https://doi.org/10.1007/BF02785366)).
* **A. Barp, E. G. Barp, F.-X. Briol, and D. Ueltschi (2015)**, *A numerical
  study of the 3D random interchange and random loop models*, J. Phys. A **48**,
  345002 ([DOI](https://doi.org/10.1088/1751-8113/48/34/345002)).
* **D. Ioffe and B. Tóth (2020)**, *Split-and-Merge in Stationary Random
  Stirring on Lattice Torus*, J. Stat. Phys. **180**, 630–653
  ([DOI](https://doi.org/10.1007/s10955-020-02487-2)).
* **K. Misaki (2026)**, *Absence of Infinite and Macroscopic Cycles in Random
  Interchange on the Square Lattice*
  ([Hexagon 2612.06176v2](https://hexagonmath.org/2612.06176v2),
  [square-interchange-lean](https://github.com/takkyu2/square-interchange-lean))
  and *Infinite and Macroscopic Cycles in Random Interchange in Dimensions
  Three and Four*
  ([Hexagon 2612.06500v1](https://hexagonmath.org/2612.06500v1),
  [interchange-3d4d-lean](https://github.com/takkyu2/interchange-3d4d-lean),
  Zenodo DOI [10.5281/zenodo.25551595](https://doi.org/10.5281/zenodo.25551595)).

No external theorem or simulation estimate is assumed as an axiom.

## Verification and reproduction

Offline integrity checks (metadata, canonical Apache-2.0 license, `Challenge`
vs `PD3/PalomarStatement` prefix identity, `module` headers, line limits,
zero proof `sorry`, upstream digests, and input manifest) run without Lean:

```bash
python3 -B scripts/check.py --manifest
```

Full Lean 4.36.0 reproduction requires `elan`, Git, Bash, Python 3.10+, and
(for dual-kernel replay on Linux x86-64) GNU `time`, working `bubblewrap`, and
the pinned `con-ron` binary from `leanprover/lean4:v4.37.0-rc2`:

```bash
lake exe cache get
lake build Challenge Solution
lake env lean -j1 -DautoImplicit=false scripts/PalomarCheck.lean
```

For the dual-kernel Palomar comparison (Lean default kernel + `con-ron --jobs=2 --verified`):

```bash
elan toolchain install leanprover/lean4:v4.37.0-rc2
export CON_RON_BIN="$(lean +leanprover/lean4:v4.37.0-rc2 --print-prefix)/bin/con-ron"
bash scripts/compare-palomar
bash scripts/check-kernel
```

[`docs/Verification.md`](docs/Verification.md) records the complete Linux x86-64
clean-build timings (756.38 s end to end for build, consumer check, exports,
Lean Comparator, and `con-ron --jobs=2 --verified` accepting 76,412
declarations; 26.86 s advisory `nanoda`; 414.95 s `leanchecker --fresh Solution`;
and Verso Challenge rendering), together with exact SHA-256 fingerprints.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE) (see
[`NOTICE.md`](NOTICE.md) for upstream attributions). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and documentation. The
recorded checks constitute a local self-assessment rather than independent peer
review. The manual workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
runs `PalomarRegistry/PalomarSubmission` pinned at
`e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` on `palomar-standard-v1`.
