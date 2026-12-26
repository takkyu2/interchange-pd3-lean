# Attribution and Licensing Notices

This repository is distributed under the [Apache License 2.0](LICENSE) and
builds on two prior Apache-2.0 Lean 4 formalizations by the same author:

* **Kou Misaki**, *Infinite and Macroscopic Cycles in Random Interchange in
  Dimensions Three and Four (Lean 4 Formalization)*, Apache-2.0,
  [takkyu2/interchange-3d4d-lean](https://github.com/takkyu2/interchange-3d4d-lean)
  (commit `5d1555d90b27f211e54e1e42fbe9199107dd509f`; Zenodo DOI
  [10.5281/zenodo.25551595](https://doi.org/10.5281/zenodo.25551595);
  [Hexagon 2612.06500v1](https://hexagonmath.org/2612.06500v1)). All 87
  modules in `Toth34/` and its entry point (renamed [`Upstream.lean`](Upstream.lean))
  are copied byte for byte alongside [`LICENSE`](LICENSE) and
  [`lean-toolchain`](lean-toolchain), with SHA-256 digests recorded in
  [`docs/upstream.sha256`](docs/upstream.sha256). The upstream `Challenge.lean`
  is excluded; [`Challenge.lean`](Challenge.lean) here is an independent
  statement for the three-dimensional ranked-cycle, continuous-path, and
  winding theorem, adapting the clock-layer definitions from `Toth34/` under
  the same license. Several modules under `PD3/` also reuse and adapt
  finite-circuit and pin-exposure techniques from `Toth34/`.
* **Kou Misaki**, *Absence of Infinite and Macroscopic Cycles in Random
  Interchange on the Square Lattice (Lean 4 Formalization)*, Apache-2.0,
  [takkyu2/square-interchange-lean](https://github.com/takkyu2/square-interchange-lean)
  (commit `fa79b21d60c40fdb39bb2cdc9e3cd5138e1dccad`;
  [Hexagon 2612.06176v2](https://hexagonmath.org/2612.06176v2)). Several
  upstream clock-layer and finite-probability modules in `Toth34/` were adapted
  from that two-dimensional formalization; the original in-file adaptation
  notices are preserved verbatim.

External Lean dependencies (including Mathlib `v4.36.0`, commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and its eight transitive packages)
are pinned in [`lake-manifest.json`](lake-manifest.json) and fetched by Lake
under their respective open-source licenses.
