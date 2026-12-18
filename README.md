# The three-colour Ramsey numbers of all paths

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · [DOI 10.5281/zenodo.25371206](https://doi.org/10.5281/zenodo.25371206)

[Read the paper](faudree_schelp_all_n.pdf) · [LaTeX source](faudree_schelp_all_n.tex) · [Deterministic supplement (ZIP)](faudree_schelp_all_n_supplement.zip) · [Citation metadata](ZENODO_METADATA.json)

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))
**Citation:** A. J. D. Russell
**Date:** 18 December 2026
**Zenodo DOI (v1.0.0):** [10.5281/zenodo.25371206](https://doi.org/10.5281/zenodo.25371206) (Concept DOI: [10.5281/zenodo.25371205](https://doi.org/10.5281/zenodo.25371205))

## Main Theorem

For every integer $n \ge 2$, the three-colour Ramsey number of the $n$-vertex path $P_n$ satisfies

$$R_3(P_n) = 2(n - 1) + (n \bmod 2),$$

resolving the 1975 conjecture of Faudree and Schelp for all orders $n \ge 2$.

## How the Proof Is Split

| Range | Orders $n$ | Method | Count |
|-|-|-|-|
| I | $2 \le n \le 10$ | Literature ($n \le 9$ in Radziszowski's survey DS1; $n = 10$ established independently in 2026 by Peter Graham, Hexagon `2611.00877` / `doi:10.5281/zenodo.23548858`, v10 `doi:10.5281/zenodo.24382551`, and by Shao, Zhu, Xu, and Kosari, `doi:10.5281/zenodo.24520706`, reproducibility archive `doi:10.5281/zenodo.23881576`) | 9 |
| II | $11 \le n \le 18$ | Unmodified stock Lean `4.33.1`, one development per order (`n = 11` archived at `doi:10.5281/zenodo.25296294`) | 8 |
| III | $19, 20, 21, 22, 23, 25, 27, 29$ | Elementary proofs with exact deterministic integer checkers | 8 |
| IV | $24, 26, 28, 30, \dots, 94, 96, 98, 100, 102$ | Pure one-colour Tier 0 domain $T_{11}$ and the Round 12 three-colour fixed point | 72 |
| V | $95, 97, 99, 101$ and $103 \le n \le 650$ | One-colour saturated inequality (stages from $k \ge 478$ down to $k \ge 102$ and even $k \ge 94$) | 552 |
| VI | $n \ge 651$ | Unmodified stock Lean `4.33.1` (`AllNTailMain.faudree_schelp_all_n_from_651`) | all |

In addition, unmodified stock Lean `4.33.1` certifies the four-block lower bound for $n \ge 4$ (`TheoremMMain.referee_raw_r3_pn_lower_all_n`) and the reduction for all $n \ge 16$ from $R_3(P_n) = N$ to the one-colour saturated inequality for $D$-degenerate graphs (`RegimeAMain.faudree_schelp_reduced_to_saturated_regime_b`, `CaseBClosure.case_b_impossible`, and `RegimeAMain.regime_a_fk_bound_all_k`).

## Archive Contents

* `faudree_schelp_all_n.tex`: Complete AMS-style LaTeX source (inline verified bibliography, zero em dashes, zero triple hyphens).
* `faudree_schelp_all_n.pdf`: Compiled 7-page PDF (`133,509` bytes, offline Tectonic `0.17.0`, 3 passes, zero warnings, zero overfull/underfull boxes).
* `faudree_schelp_all_n_supplement.zip`: Self-contained deterministic supplement (`70` files, `834,039` bytes) containing Python 3 standard-library replay programs, SHA-256-pinned domain and price inputs, complete proof documents (`proofs/` and `elementary/`), and blinded automated review packets and reports (`referee/`).
* `ZENODO_METADATA.json`: Structured archival deposit metadata.
* `LICENSE-CODE.txt`: MIT licence for original verification code and companion data.
* `SHA256SUMS`: SHA-256 digests of every release file.

## Reproducible Verification

Requires Python 3.11 or newer (standard library only, no third-party packages, no network):

```sh
shasum -a 256 -c SHA256SUMS
unzip faudree_schelp_all_n_supplement.zip -d /tmp/fs
cd /tmp/fs/faudree_schelp_all_n_supplement
shasum -a 256 -c SHA256SUMS
python3 -B run_supplement.py
python3 -B -O run_supplement.py
```

Both harness runs execute all 15 tasks (SHA-256 pin check, WALL15 contraction-height guards, Round 12 three-colour closure forward and reversed, seven elementary checkers for $P_{19}$ through $P_{29}$, and five one-colour stage checkers from $k \ge 478$ down to $k \ge 174$) under both `python3 -B` and `python3 -B -O`, requiring exit status `0`, empty standard error, and byte-identical standard output.

## Typesetting

```sh
tectonic -C --keep-logs -r 3 faudree_schelp_all_n.tex
```

## Honest Scope, AI Collaboration Disclosure, and Licensing

The author directed the problem formulation, overall proof strategy, literature checks, and verification pipeline, and takes full responsibility for the mathematical content of this release. Large language models and automated reasoning workflows (including OpenAI Codex/GPT, Anthropic Claude, and Google Gemini systems) were used extensively for proof search, case analysis, writing of certificate checkers, drafting, adversarial review, and Lean 4 formalisation.

* **Formalised in stock Lean `4.33.1`:** Orders $11 \le n \le 18$, all $n \ge 651$, the lower bound for $n \ge 4$, and the reduction for $n \ge 16$ (zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
* **Not formalised in Lean:** Ranges III, IV, and V ($19 \le n \le 650$) rest on ordinary mathematical arguments, much of them AI-assisted, together with exact deterministic integer computations replayed by `faudree_schelp_all_n_supplement.zip`. They were audited by two zero-tool blinded automated reviews (Claude Opus 5.5, both returning `ACCEPT`), which are not a substitute for human refereeing. Full Lean 4 formalisation of the middle ranges and independent human peer review remain future work, and this release is presented as a preprint-level claim until refereed.

Manuscript and explanatory text: CC-BY-4.0. Original verification code and companion data: MIT (`LICENSE-CODE.txt`).
