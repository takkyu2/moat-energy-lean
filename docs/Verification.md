# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Theorem index](Theorems.md) ·
[Proof guide](Proof.md) · [Canonical log](verification/canonical-2.log) ·
[Comparator log](verification/comparator-1.log) ·
[con-ron log](verification/con-ron-1.log) ·
[NanoDa log](verification/nanoda-1.log) ·
[Verso log](verification/render-1.log) ·
[Input manifest](verification/sources.sha256)

This document records the clean Linux verification executed for all 8
comparison targets in [`comparator.json`](../comparator.json), together with
the archived fingerprints, dual-kernel replay outputs, Verso rendering records,
and `PalomarSubmission` static contract checks.

## Observed timings and resource usage

All kernel and build checks were run on an `x86_64` Linux host against Lean
`v4.36.0` and Mathlib `v4.36.0` inside cgroup v2 scopes capped at 32 GiB RAM
and 16 vCPU for the clean `Solution` build, export, Comparator, `con-ron`, and
advisory NanoDa stages (6 vCPU for the protected `Challenge`, Verso render,
static, and local-CLI check stages), matching Palomar's
`palomar-namespace-16x32-v1` envelope while using the pinned Mathlib
dependency cache read-only and building all 2,249 local `Solution` modules from
an empty `.lake/build` output directory. Host-specific absolute path prefixes
in [`canonical-2.log`](verification/canonical-2.log) have been normalized to
`./` without altering any warnings, timings, or digests.

| Stage | Wall time (s) | Max RSS (KiB) | Cgroup peak (bytes) | Outcome |
| --- | ---: | ---: | ---: | --- |
| Protected `Challenge` build ([`canonical-2.log`](verification/canonical-2.log)) | 1.644 | 2,003,676 | 366,161,920 | Exit 0; 17 direct Mathlib imports |
| Protected `Challenge` source-dependency check | 0.034 | 89,060 | 366,161,920 | Exit 0 |
| Protected `Challenge` export | 6.558 | 3,698,844 | 857,751,552 | Exit 0; 176,606,903 B (`da35344b...`) |
| Clean `Solution` build (2,249 local modules) | 1,727.211 | — | 12,846,342,144 | Exit 0; 11,540 Lake jobs; 11.96 GiB peak |
| `Solution` export | 30.466 | 5,941,284 | 2,107,457,536 | Exit 0; 729,499,020 B (`4d4c483a...`) |
| Lake Comparator + Lean default kernel ([`comparator-1.log`](verification/comparator-1.log)) | 137.464 | 1,503,316 | 2,459,799,552 | Exit 0; all 8 targets matched and accepted |
| `con-ron --verified` bulk replay ([`con-ron-1.log`](verification/con-ron-1.log)) | 19.205 | 673,832 | 742,817,792 | Exit 0; 66,414 declarations accepted on first pass (8 MiB default stack) |
| Advisory NanoDa replay ([`nanoda-1.log`](verification/nanoda-1.log)) | 24.965 | 832,188 | 888,131,584 | Exit 0; accepted |
| **Sum of core phases (excluding NanoDa)** | **1,922.582** | — | **11.96 GiB max** | **Sum of individual phase durations (9.71% of 19,800 s budget)** |
| **Sum including advisory NanoDa** | **1,947.547** | — | **11.96 GiB max** | **All kernels accepted identical export** |
| Isolated Verso render of `Challenge.lean` ([`render-1.log`](verification/render-1.log)) | 65.409 | — | 2,666,627,072 | Exit 0; 73 files, 2,041,668 B total (767,856 B HTML), 8/8 targets audited |
| Ordinary local CLI `lake comparator` ([`local-cli-1.log`](verification/local-cli-1.log)) | 181.746 | 1,503,204 | — | Exit 0; `Your solution is okay!` |
| Full modular `con-ron --verified --olean --modular` | 1,423.564 | 3,608,744 | — | Exit 0; 7,483 modules, 32,824 edges, 543,318 declarations |
| Extended axiom audit ([`verify-recount.log`](verification/verify-recount.log)) | 187.869 | 8,731,764 | — | Exit 0; 7,672 declaration axiom queries, `[propext, Classical.choice, Quot.sound]` only |

## Complete Lean source byte-identity

During packaging into this standalone repository, **not a single byte of any
Lean source file or Lake configuration file was modified**:

- All 2,250 `.lean` files (`Challenge.lean`, `Spec.lean`, `Solution.lean`, and
  all 2,247 modules under `Moat/`), as well as `lean-toolchain`,
  `lakefile.toml`, `lake-manifest.json`, and `comparator.json`, are
  **byte-for-byte identical** to the Linux-verified Palomar package.
- Only repository-level documentation, metadata (`README.md`,
  `formalization.yaml`, `CITATION.cff`, `NOTICE`, `docs/`), the verbatim
  official Apache-2.0 `LICENSE` (`cfc7749b...`), offline audit scripts
  (`scripts/`), and the manual preflight workflow
  (`.github/workflows/palomar-preflight.yml`) were added or polished.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Verification host | Linux `x86_64` (16 vCPU / 32 GiB cgroup v2 scope; Bubblewrap 0.12.0 isolation) |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned Git packages) |
| `con-ron` binary (Linux, `v4.37.0-rc2`) | SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `NanoDa` binary (advisory) | SHA-256 `8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0, 11,358 B) |
| `Challenge.lean` SHA-256 | `16e28986befe2d4e67ea91aaf22af5c806bb3a5c3aaa1c12faaad879b67590f0` (578 lines, 23,914 B) |
| `Solution.lean` SHA-256 | `c8bee570dc73815ed3e9c9ab15e9a46b19610c0a2ca3c8dfa1b9574e4dc10011` (382 lines, 12,828 B) |
| `Spec.lean` SHA-256 | `2dd52e930c8cc22ca85aa8fdc8502171101db7c3034450e64798ea6dbef6c3a2` (53 lines, 1,999 B) |
| `Lean SHA256` (all 2,250 `.lean` files) | `0872fe6fa478a0aa0e73f43372d706ad51d4f269c06e711891f8eb1db9431396` (198,997 lines, 8,156,465 B) |
| `Challenge` export SHA-256 | `da35344b39e47b889cacf9a3395ee452aa3de09feb151937ac4fda8aa41b9004` (176,606,903 B) |
| `Solution` export SHA-256 | `4d4c483a325dc76613955fb3131dba777655d71b020eef7da9cf7c32fc86dd76` (729,499,020 B) |
| Lean source inventory | 2,250 `module` files (2,249 in `Solution` closure, 0 unused; max 578 lines) |

## Reproducing the verification

Start from a clean Linux checkout with Git, Bash, `elan`, Bubblewrap (`bwrap`),
and Python 3.11+ installed, set `CON_RON` to the pinned `con-ron` executable,
and run from the repository root:

```sh
python3 -B scripts/check.py --manifest
lake exe cache get
VERIFY_JOBS=4 ./scripts/verify.sh
```

The first command runs offline without invoking Lean or creating a `.lake/`
directory.

## PalomarSubmission static contract checks

Using [`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, we ran its metadata
contract validator (`scripts/submission_contract.py`), source requirements
checker (`scripts/source_requirements.py`), and manifest/comparator/license
checks against this standalone repository. All static checks passed with zero
errors, as recorded in [`docs/verification/registry.log`](verification/registry.log).
Hosted GitHub Actions execution, Palomar Registry submission, and independent
human peer review remain outside the scope of this local verification record.
