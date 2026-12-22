# The three-colour Ramsey numbers of all paths

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.1.0 · [DOI 10.5281/zenodo.25542440](https://doi.org/10.5281/zenodo.25542440)

[Read the paper](faudree_schelp_all_n.pdf) · [LaTeX source](faudree_schelp_all_n.tex) · [Frozen Lean check module](lean/RefereeIndependentCheck.lean) · [Deterministic supplement (ZIP)](faudree_schelp_all_n_supplement.zip) · [Citation metadata](ZENODO_METADATA.json)

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))
**Citation:** A. J. D. Russell
**Date:** 22 December 2026
**Zenodo DOI (`v1.1.0`):** [10.5281/zenodo.25542440](https://doi.org/10.5281/zenodo.25542440) (Concept DOI: [10.5281/zenodo.25371205](https://doi.org/10.5281/zenodo.25371205); supersedes `v1.0.0`, 18 December 2026, [10.5281/zenodo.25371206](https://doi.org/10.5281/zenodo.25371206))

## Main Theorem

For every integer $n \ge 2$, the three-colour Ramsey number of the $n$-vertex path $P_n$ satisfies

$$R_3(P_n) = 2(n - 1) + (n \bmod 2),$$

resolving the 1975 conjecture of Faudree and Schelp for all orders $n \ge 2$.

Version `1.1.0` completes the unmodified stock Lean `4.33.1` formalisation for **every integer $n \ge 11$**, including all $632$ middle orders $19 \le n \le 650$, unified under `FaudreeSchelpAllN.faudree_schelp_all_n_from_11` and restated in `RefereeIndependentCheck.lean` (including definition-free raw symmetric edge-colouring upper and lower bounds). Orders $2 \le n \le 10$ rely on the cited literature ($n \le 9$ in Radziszowski's Dynamic Survey DS1; $n = 10$ established independently in 2026 preprints by Peter Graham and by Shao, Zhu, Xu, and Kosari).

## Range Partition and Lean 4.33.1 Closure

| Range | Orders $n$ | Ordinary outline | Lean `4.33.1` entry module (closure size) | Count |
|-|-|-|-|-:|
| I | $2 \le n \le 10$ | Literature (Radziszowski DS1; Graham 2026; Shao et al. 2026) | External literature | 9 |
| II | $11 \le n \le 18$ | None given here | `RangeI_11_18` (`325`) | 8 |
| III | $19, 20, 21, 22, 23, 25, 27, 29$ | Elementary proofs with exact checkers | `RangeIIIMain` (`338`) | 8 |
| IV | $24, 26, 28$; all $30 \le n \le 94$; $96, 98, 100, 102$ | Tier 0 domain $T_{11}$ and three-colour fixed point | `RangeIVMain` (`28,928`) | 72 |
| V | $95, 97, 99, 101$; all $103 \le n \le 650$ | One-colour saturated inequality | `RangeVMain` (`10,987`) | 552 |
| VI | $n \ge 651$ | One-colour saturated inequality ($k \ge 478$) | `AllNTailMain` (`98`) | $\infty$ |

Together with `FaudreeSchelpAllN` itself, the five formalised closures form the `39,041`-module closure (`39,039` local project modules plus the two pinned upstream Formal Conjectures modules `EdgeColouring` and `Ramsey`).

## Mechanical Verification Ledger

* **Lean `4.33.1` commit:** `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
* **Formal Conjectures commit:** `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
* **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474`
* **`lean/pins.json` SHA-256:** `5720053c4ddb73eed168d817e4137aa4017c4998667dab2863670e44a82da899`

| Gate | Scope | Cost | Result / receipt |
|-|-|-:|-|
| Static source scan | 39,041 modules + check module (`verification/gate_scan.json`) | local | PASS (0 violations, 0 stray) |
| External import floor | 36 Mathlib/core imports (one `leanchecker --fresh` run) | 225.63 s | PASS (peak RSS 1.38 GB) |
| Distributed rebuild | 39,041 modules (27,449 `x86_64`, 11,592 `arm64`) | 272.53 CPU-h | PASS (byte-identical `.olean`) |
| Per-module replay | 39,041 modules (`LeanChecker.replayFromImports`) | 242.33 CPU-h | PASS (39,041/39,041 ok) |
| Check module and axioms | `lean/RefereeIndependentCheck.lean` (3 theorems) | 143.56 s | standard axioms only (`.olean` `23ace638`) |
| Root `leanchecker` | `FaudreeSchelpAllN` and `RefereeIndependentCheck` | 90.49 s / 120.92 s | PASS (`rc=0` both, peak 5.51 GB) |
| Supplement checksums | `faudree_schelp_all_n_supplement.zip` (70 files) | local | PASS (69/69 SHA-256 OK) |
| Supplement replay | 15 tasks (`python3 -B` vs. `python3 -B -O`) | local | PASS (15/15 byte-identical) |

All three exported theorems in `RefereeIndependentCheck.lean` (`frozen_faudree_schelp_all_n_from_11`, `frozen_raw_upper_from_11`, and `frozen_raw_lower_from_11`) depend strictly on `propext`, `Classical.choice`, and `Quot.sound`. A single-process `leanchecker --fresh` run over all `39,041` modules simultaneously was not carried out.

## Archive Contents

* `faudree_schelp_all_n.pdf`: Compiled 12-page PDF (`173,133` bytes, offline Tectonic `0.17.0`, 3 passes, zero warnings, zero overfull/underfull boxes).
* `faudree_schelp_all_n.tex`: Self-contained AMS-style LaTeX source.
* `faudree_schelp_all_n_lean_v1.1.0.tar.xz` (attached to the `v1.1.0` GitHub release and Zenodo record; SHA-256 `9c6fc9b8cddace964defe3da462e958f8ee029dd8db59a510c69d4d73d4dd100`): Complete compressed archive of all `39,040` Lean source files (`lean/src/`), `lean/pins.json`, certification scripts, and full verification receipts (`verification/LEAN_CERTIFICATION.json`, `verification/module_manifest.json`, `verification/module_receipts.jsonl.xz`, and gate JSON files).
* `faudree_schelp_all_n_supplement.zip`: Self-contained deterministic Python supplement (`70` files, `834,039` bytes) replaying 15 finite checks for the ordinary outline.
* `lean/` and `verification/` (in this repository): Frozen top-level Lean files (`FaudreeSchelpAllN.lean`, `RefereeIndependentCheck.lean`), build/certification scripts (`cleanroom_certify.py`, `lean_build.py`, `shard_worker.py`, `ReplayBatch.lean`), and summary gate receipts.
* `ZENODO_METADATA.json`, `LICENSE-CODE.txt`, `SHA256SUMS`: Archival metadata, MIT code licence, and repository file digests.

## Reproducible Verification

Verify repository digests and replay the deterministic Python supplement:

```sh
shasum -a 256 -c SHA256SUMS
unzip faudree_schelp_all_n_supplement.zip -d /tmp/fs
cd /tmp/fs/faudree_schelp_all_n_supplement
shasum -a 256 -c SHA256SUMS
python3 -B run_supplement.py
python3 -B -O run_supplement.py
```

To reproduce the Lean `4.33.1` certification from `faudree_schelp_all_n_lean_v1.1.0.tar.xz`:

```sh
tar -xJf faudree_schelp_all_n_lean_v1.1.0.tar.xz
python3 lean/shard_worker.py --help
python3 lean/cleanroom_certify.py --help
```

To rebuild the manuscript PDF offline:

```sh
tectonic -C --keep-logs -r 3 faudree_schelp_all_n.tex
```

## Acknowledgements and Use of Automated Tools

The author directed the problem formulation, proof strategy, literature checks, and verification pipeline, and takes full responsibility for the mathematical content of this release. Large language models and automated reasoning workflows (including OpenAI Codex/GPT, Anthropic Claude, and Google Gemini systems) were used to assist with proof search, case analysis, drafting, adversarial review, and Lean 4 formalisation. For every integer $n \ge 11$, no step of the main theorem relies on trusting AI-generated text: the complete proof is independently machine-checked by the unmodified Lean `4.33.1` kernel using only the standard axioms (`propext`, `Classical.choice`, and `Quot.sound`), and all Lean sources, verification receipts, and companion scripts are publicly archived for reproducible verification.

Manuscript and explanatory text: CC-BY-4.0. Original Lean formalisation, verification code, and companion data: MIT (`LICENSE-CODE.txt`).
