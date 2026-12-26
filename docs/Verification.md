# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Clean build & comparator log](verification/palomar-clean.log) ·
[Static preflight log](verification/palomar-preflight.log) ·
[Outcomes & NanoDa log](verification/palomar-outcomes.log) ·
[Kernel replay log](verification/palomar-kernel.log) ·
[Verso render log](verification/palomar-render.log) ·
[Input manifest](verification/sources.sha256)

This document records the local mechanical verification executed on 2026-12-26
UTC on a Linux `x86_64` host from a clean extracted Palomar source package
(reusing only the pinned external Mathlib package cache, with no prebuilt
project `.lake/build` directory), together with the post-packaging metadata and
comment-only audit performed on this standalone repository.

## Summary of verified checks (2026-12-26 UTC)

From a fresh build of the extracted package through completion of the mandatory
dual-kernel checks (Lean Comparator + `con-ron --jobs=2 --verified`), wall-clock
time was **756.38 seconds (12 minutes 36 seconds)** with peak cgroup memory
(including page cache) **7,179,325,440 bytes (6.69 GiB)** and peak single-process
RSS **4,630,372 KiB (4.42 GiB)**. Adding the post-check outcome parser and
advisory `nanoda` (4 threads) brought the combined check duration to **783.81
seconds**.

| Stage | Elapsed time | Peak RSS | Outcome |
| --- | ---: | ---: | --- |
| Clean build (`lake build Challenge Solution`) | 552.99 s | 1.54 GiB | 9,329 jobs succeeded; expected single `sorry` warning only at `Challenge.lean:611` |
| External consumer check (`scripts/PalomarCheck.lean`) | 1.32 s | 1.90 GiB | `Interchange3D.ranked_paths_and_winding` type-checked; `PD3.StrongTheorem` recovered; axioms `[propext, Classical.choice, Quot.sound]` |
| `Challenge` NDJSON export (34 roots) | 14.20 s | 3.57 GiB | 418,181,501 bytes |
| `Solution` NDJSON export (34 roots) | 26.70 s | 4.42 GiB | 732,793,539 bytes (SHA-256 `8e4a578262a59ada...`) |
| Lean Comparator (`lake comparator`) | 141.12 s | 1.60 GiB | Accepted by Lean default kernel (`Your solution is okay!`) |
| `con-ron --jobs=2 --verified` | 19.87 s | 0.63 GiB | Accepted **76,412 declarations** |
| **Mandatory total** (`scripts/compare-palomar`) | **756.38 s** | **4.42 GiB** | Exit 0; cgroup `memory.peak` 6.69 GiB |
| Advisory `nanoda` (4 threads) + outcome audit | 27.43 s | 0.77 GiB | `nanoda` accepted (`26.86 s`, exit 0) |
| Independent empty-kernel replay (`leanchecker --fresh Solution`) | 414.95 s | 4.34 GiB | Full replay of `Solution` and all imports succeeded |
| Verso Challenge rendering and sanitization | 47.76 + 9.78 s | 5.90 GiB | Full declaration anchor verified; sanitized HTML 945,388 bytes |

All raw logs from this run are preserved verbatim under
[`docs/verification/`](verification/).

## Post-packaging documentation and comment-only audit

When packaging the verified source tree into this standalone repository:

1. [`Challenge.lean`](../Challenge.lean) (SHA-256
   `dfa176e5cad715522248f7e97258f29cf952130cddb8fefe60273aa89c48afb6`, 621 lines,
   31,145 bytes), [`PD3/PalomarStatement.lean`](../PD3/PalomarStatement.lean)
   (`4c127d5dab7aa7c349f8e5d991c7d2a5029def6b6bf5ba0c5239b562d1a2df18`),
   [`Upstream.lean`](../Upstream.lean), all 87 [`Toth34/`](../Toth34/) modules
   (checked by [`docs/upstream.sha256`](upstream.sha256)),
   [`scripts/PalomarCheck.lean`](../scripts/PalomarCheck.lean),
   [`comparator.json`](../comparator.json), [`LICENSE`](../LICENSE),
   [`lean-toolchain`](../lean-toolchain), [`lakefile.toml`](../lakefile.toml),
   and [`lake-manifest.json`](../lake-manifest.json) remain **100% byte-for-byte
   identical** to the verified 2026-12-26 package.
2. Twelve internal docstrings (in `Specification.lean`, `Solution.lean`,
   `PD3/AbelSample.lean`, `PD3/AxisClosure.lean`, `PD3/Exposure.lean`,
   `PD3/FiniteWindow.lean`, `PD3/FirstTrace.lean`, `PD3/FreshEnergy.lean`,
   `PD3/PinCorrection.lean`, `PD3/PowerDecompose.lean`, `PD3/Reduction.lean`,
   and `PD3/SignedCross.lean`) were edited strictly within comments to replace
   dangling references to unpublished internal note equation numbers with
   self-contained mathematical descriptions. Line counts and every single
   non-comment Lean token across all **1,267 `.lean` files** remain
   **byte-for-byte identical** (verified comment-stripped `Code SHA256`:
   `793c3e77c19e7511b995069be5bd9e1bc3fcb43e2f337e4cf912afdb4dccc2d4`).
3. Support metadata and documentation (`README.md`, `formalization.yaml`,
   `CITATION.cff`, `NOTICE.md`, `docs/Proof.md`, `docs/Verification.md`,
   `scripts/check.py`, `.github/workflows/palomar-preflight.yml`, `.gitignore`)
   were aligned with the Palomar v0.4 contract (`PalomarSubmission` commit
   `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`) and verified offline with
   `python3 -B scripts/check.py --manifest` and the official `PalomarSubmission`
   static validator.

## Axioms and transitive scope

Every exported target and transitive local declaration depends solely on Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

* The full `Solution` closure spans 1,265 modules (`Solution.lean`,
  `Specification.lean`, `Upstream.lean`, 1,175 `PD3/` modules, and 87 `Toth34/`
  modules), with 13,669 public local declarations and 16,531 total local
  declarations (including private helpers); the transitive local dependency
  closure of `Interchange3D.ranked_paths_and_winding` spans 1,228 modules and
  13,646 local declarations, and `con-ron --jobs=2 --verified` independently
  accepted all 76,412 exported declarations.
* All 1,267 `.lean` files begin with the `module` header, have at most 677
  physical lines (`Solution.lean`), and contain zero `sorry` occurrences outside
  the single intentional placeholder at `Challenge.lean:611`.
* `Challenge.lean` imports 29 explicit `Mathlib.*` submodules and zero project
  modules; no proof module imports `Challenge`.

## Pinned environment and fingerprints

| Item | Checked value |
| --- | --- |
| Verification host (2026-12-26 UTC) | Linux `x86_64`, 8 vCPU limit, 84 GiB RAM limit |
| Lean toolchain | `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 9 pinned packages) |
| `con-ron` (Linux `x86_64`, Lean `v4.37.0-rc2`) | SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `PalomarSubmission` static suite | Commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `Challenge.lean` SHA-256 | `dfa176e5cad715522248f7e97258f29cf952130cddb8fefe60273aa89c48afb6` (621 lines, 31,145 bytes) |
| `PD3/PalomarStatement.lean` SHA-256 | `4c127d5dab7aa7c349f8e5d991c7d2a5029def6b6bf5ba0c5239b562d1a2df18` |
| Comment-stripped `Code SHA256` (1,267 `.lean` files) | `793c3e77c19e7511b995069be5bd9e1bc3fcb43e2f337e4cf912afdb4dccc2d4` |
| Manifest `Lean SHA256` (1,267 `.lean` files) | `581cfd1893bebba0009636b8101c8f768dea422a35396e14f12fc9781baf4cbe` |
| Manifest `Inputs SHA256` (1,280 verification inputs) | `d2ac518a60c97eec183f964e3c246236a4d10a975869bea583c375e82747cb0a` |

## Reproducing from a fresh checkout

Offline source, metadata, and fingerprint verification (no Lean installation
needed):

```bash
python3 -B scripts/check.py --manifest
```

Lean build and consumer check (any platform supported by Lean 4.36.0):

```bash
lake exe cache get
lake build Challenge Solution
lake env lean -j1 -DautoImplicit=false scripts/PalomarCheck.lean
```

Full dual-kernel comparison on Linux `x86_64` (requires GNU `time`, working
`bubblewrap`, and the pinned `con-ron` binary from `leanprover/lean4:v4.37.0-rc2`):

```bash
elan toolchain install leanprover/lean4:v4.36.0
elan toolchain install leanprover/lean4:v4.37.0-rc2
export CON_RON_BIN="$(lean +leanprover/lean4:v4.37.0-rc2 --print-prefix)/bin/con-ron"
export COMPARATOR_BWRAP="$(command -v bwrap)"
export LEAN_NUM_THREADS=8
lake exe cache get
bash scripts/compare-palomar
bash scripts/check-kernel
```

On GitHub Actions (once the repository is public),
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
runs the official `PalomarRegistry/PalomarSubmission` verification workflow
pinned at `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` on `palomar-standard-v1`.
The local timings above do not include remote source fetching, cache cold
starts, CI queue time, or editorial review and do not guarantee acceptance by
any external service.
