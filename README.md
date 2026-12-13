# All-character permanental dominance for every non-giant primitive permutation group

**Authors:** Peiwei Wu (ORCID [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)) and Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`, ORCID [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485))

**Version:** `2.1.0` (December 13, 2026) · [Zenodo Concept DOI `10.5281/zenodo.25079105`](https://doi.org/10.5281/zenodo.25079105)

> **5/5 Quadruple-Kernel + `--fresh` Lean 4 + Rust `nanoda_bin` Verified (`5/5` PASS):** Pure Lean 4.35.0 formalization package `LiebP2` under [`lean/`](lean/) with **zero external dependencies** (`external_packages: []`, no Mathlib): `40` `.lean` files, `19,932` lines, `624` public theorems, `72` explicit `LiebP2.Audit` targets (including `11` definitional `rfl` specification/parameter locks and `verified_bundle`), `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms (standard Lean axioms `[propext, Classical.choice, Quot.sound]` only), independently verified across `lake --wfail build LiebP2` (`0` warnings), `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lake env leanchecker --fresh LiebP2.Audit`, and Rust `nanoda_bin` (`Checked 6976 declarations with no errors`). Continuous complex Hilbert-space/PSD analytic arguments, the remaining analytic cases of Table 4 not encoded in `LiebP2`, the three companion preprints, and GAP `PrimGrp` completeness remain proved analytically in the manuscript and checked by the exact-rational Python (`verify_all.py`) and GAP 4.16.1 (`replay_gap_census.g`) reconciliation suites.

---

## Overview

This repository accompanies the preprint *All-character permanental dominance for every non-giant primitive permutation group* (`paper/main.tex`, compiled PDF `paper/main.pdf`) and contains both the pure Lean 4.35.0 formalization package (`lean/`) and the complete exact-rational verification suite (`verify_all.py`, `verifiers/`).

We prove that for every degree $n \ge 1$, every non-giant primitive permutation group $G \le S_n$ ($A_n \not\le G$), every irreducible complex character $\chi \in \operatorname{Irr}(G)$, and every complex Hermitian positive semidefinite $n \times n$ matrix $A$,
$$d_G^\chi(A) := \sum_{g \in G} \chi(g)\prod_{i=1}^n a_{i, g(i)} \le \chi(1)\operatorname{per}(A),$$
with equality for positive definite $A$ if and only if $A$ is diagonal (Theorem A).

Combining our finite completion of degrees $8 \le n \le 531$ (all 2,845 non-giant primitive actions in $33 \le n \le 531$ together with all 90 non-solvable non-giant primitive actions in $8 \le n \le 32$) and our self-contained exact character certificates for all 34 irreducible characters across the four residual actions $(\mathrm{ASL}(3,2), 8)$, $(\mathrm{P\Gamma L}_2(8), 9)$, $(\mathrm{PGL}_2(5), 6)$, and $(\mathrm{PSL}_2(5), 6)$ with prior large-degree ($n \ge 532$), solvable primitive, and degree-seven $\mathrm{GL}_3(2)$ bounds—without relying on any external $S_6$ subgroup preprint—we also establish Theorem B:
- Outside the three permutation-equivalence classes $\mathcal{E} = \{(\mathrm{PGL}_2(5), 6),\; (\mathrm{ASL}(3,2), 8),\; (\mathrm{P\Gamma L}_2(8), 9)\}$, unweighted absolute-monomial dominance $\sum_{g \in G} |m_g(A)| \le \operatorname{per}(A)$ and unitary vector-state dominance $\sum_{g \in G} m_g(A)\rho(g) \preceq \operatorname{per}(A)\,I$ hold for every finite-dimensional unitary representation $\rho$ of $G$—including all five simple Mathieu groups in their natural actions ($M_{11}, M_{12}, M_{22}, M_{23}, M_{24}$), the twelve-point action of $M_{11}$, the extension $M_{22}{:}2$, $\mathrm{O}_7(2)$, $\mathrm{ASL}(5,2)$, $\mathrm{AGL}(4,2)$, $\mathrm{P\Gamma L}_2(9)$, and $(\mathrm{PSL}_2(5), 6)$ via the exact unweighted bound $20\sum_{g \in \mathrm{PSL}_2(5)} |m_g(A)| \le 19\operatorname{per}(A) + \prod_i a_{ii}$.
- For the two conjugate cubic characters $\xi, \bar\xi$ of $\mathrm{P\Gamma L}_2(8)$ in degree nine, an exact 282-row positive decomposition (279 Eisenstein- and real-weighted Hermitian exchange squared norms plus three central block polynomials) on all 283 Hermitian orbit coordinates certifies $8d_G^\chi(A) \le 7\operatorname{per}(A) + \prod_i a_{ii}$.
- Within $\mathcal{E}$, all 23 nonlinear irreducible characters ($\chi(1) > 1$) satisfy the strictly stronger weighted absolute-monomial bound $\sum_{g \in G} |\chi(g)|\,|m_g(A)| \le \chi(1)[D(A) + \alpha(\operatorname{per}(A) - D(A))]$ with explicit certified rational slope $\alpha < 1$, and all six linear characters in $\mathcal{E}$ satisfy exact signed certificates with $\alpha < 1$; combined with the five characters of $\mathrm{PSL}_2(5)$, this yields strict dominance on every positive-diagonal non-diagonal Hermitian PSD matrix (including singular matrices) across all 34 residual characters.

## Lean 4 Formalization and 5/5 Kernel Verification

The [`lean/`](lean/) directory contains the self-contained pure Lean 4.35.0 formalization package `LiebP2` (`40` `.lean` files, `19,932` lines, `external_packages: []`, zero Mathlib):

- **`LiebP2.AlgebraCore`**: Universal `P3PathAlgebra`, Eisenstein $\mathbb{Z}[\omega]$ Hermitian algebra, exact squared-radical bounds, and exact trace-simplex Lagrange spectral matrix inversions $M_d M_d^{-1} = I_d$ for $d = 2, \dots, 12$.
- **`LiebP2.Deg6`**: 100% first-principles degree-6 actions $\mathrm{PGL}_2(5)$ (all 7 irreps, 57 rows) and $\mathrm{PSL}_2(5)$ (all 5 irreps plus unweighted absolute-monomial dominance at slope $19/20$, 47 rows).
- **`LiebP2.ASL32`**: $\mathrm{ASL}(3,2)$ (order 1,344, 11 classes, all 11 irreps, 64 real orbits, 311 rows, 10 exact positive rational bases, 50 compact first-principles exchange rows, and sparse $\mathbb{Z}[\omega]$ Gram verification).
- **`LiebP2.PGammaL28`**: $\mathrm{P\Gamma L}_2(8)$ (order 1,512, 11 classes, all 11 irreps in $\mathbb{Z}[\omega]$, 201 real and 283 Hermitian coordinates, the 282-row Eisenstein $\mathbb{Z}[\omega]$ SOS decomposition at slope $7/8$ for the conjugate cubic pair, the 200-row principal certificate at slope $3/4$, 4 higher-degree absolute profiles, and $\mathbb{Z}[\omega]$ Gram verification).
- **`LiebP2.M12`**: Mathieu group $M_{12}$ 25-cell rational cover on $[1/4, 49]$ (8,402 positive prices), exact 33-term Taylor logarithm bounds, analytic end ranges ($E \le 1/4$ and $E \ge 49$), induced representation decomposition (dimension 5,040), 181 atomic factors, and 469 central $S_{12}$ atoms.
- **`LiebP2.CensusT3`**: 73 squared-rational certified $\beta_\ell$ bounds, all 36 mid-range actions in $18 \le n \le 32$, all 2,845 large-degree actions in $33 \le n \le 531$, and the 188-action reconciliation in $1 \le n \le 32$ ($95 + 3 + 36 + 54$).
- **`LiebP2.SmallDeg`**: $\mathrm{PGL}_2(11)$ and $\mathrm{PSL}_2(11)$ with 7 frame obstructions, the 41-atom matching basis for $\mathrm{P\Gamma L}_2(9)$, the 27-cut $\mathrm{PSL}_2(8)$ certificate, the 59-cut $\mathrm{PGL}_2(7)$ core, capacity bounds at $p = 14/3$ and $p = 16/3$, and the 34-irrep slope ledger.
- **`LiebP2.SpecGate` & `LiebP2.Audit`**: `11` definitional `rfl` specification/parameter locks (`*_spec_rfl`) and the unified theorem `LiebP2.Audit.verified_bundle : MainCertificateStatement`.

All `624` public theorems and `72` explicit audit targets passed **5/5 independent kernel checks** with `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Lean 4.35.0** (`lake --wfail build LiebP2`) — `0` errors, `0` warnings (`2,307.90s`; [`lean/axioms_report.txt`](lean/axioms_report.txt)).
2. **`leanchecker --from-export`** — `PASS` (`5,118.89s`; [`lean/audit_report.json`](lean/audit_report.json)).
3. **`leanchecker-paranoid --from-export`** — `PASS` (`6,608.35s`; [`lean/audit_report.json`](lean/audit_report.json)).
4. **`lake env leanchecker --fresh LiebP2.Audit`** — `PASS` (`5,540.74s`; [`lean/audit_report.json`](lean/audit_report.json)).
5. **Rust `nanoda_bin`** — `PASS` (`2,313.60s`, `4` threads; `Checked 6976 declarations with no errors`; [`lean/nanoda_report.txt`](lean/nanoda_report.txt)).

The compressed proof export archive `lieb_p2_export.ndjson.gz` (`9,230,628` bytes; gzip SHA-256 `10de8d63ed3b6309b058049138ddc8fca0df5770e3fb97ab96538f3696681323`; uncompressed NDJSON `56,509,321` bytes, SHA-256 `9b1b0f05214ea2b80a41023f7318d212af467188384ddf5d8759d489a35d87aa`) is distributed as a release asset on both GitHub and Zenodo.

To replay the full Lean 4 build and 5-kernel audit (requires Lean 4.35.0, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin`):

```bash
cd lean
OMP_NUM_THREADS=1 python3 check_lean.py --fresh --threads 4 --json-out audit_report.json --archive lieb_p2_export.ndjson.gz
```

## Contents

- `paper/main.tex` — Complete LaTeX source of the manuscript.
- `paper/main.pdf` — Compiled PDF (built with Tectonic, zero warnings / zero overfull or underfull boxes).
- `lean/` — Pure Lean 4.35.0 formalization package `LiebP2` (`40` `.lean` files, `19,932` lines, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `check_lean.py`, `audit_report.json`, `nanoda_report.txt`, `axioms_report.txt`).
- `verify_all.py` — Master verification driver (requires Python 3.10 or later, standard library only; verifies stdlib-only imports, zero `ast.Assert` statements, zero floating-point literals, and zero dynamic code execution across all 20 Python files, and executes all 19 standalone verifiers).
- `verifiers/` — All 19 standalone exact-rational Python verifiers (including `cert_asl32_allchars.py`, `cert_pgammal28_highdeg.py`, `cert_pgammal28_cubic.py`, and `cert_pgl25_psl25_allchars.py`), compressed GAP 4.16.1 `PrimGrp` 5.0.0 catalogue data (`primgrp_ge33_and_mid_data.json.gz`), the 54-action census ledger (`census_54.json`), two exact dual-certificate JSON tables for $\mathrm{PGL}_2(7)$ and $\mathrm{PSL}_2(8)$, the deterministic GAP reconciliation manifest (`replay_gap_manifest.g`, tied byte-for-byte to the compressed catalogue data by `cert_ge33_and_mid.py`), and the independent GAP 4.16.1 full-reconciliation script (`replay_gap_census.g`).
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `SHA256SUMS.txt` — Citation, archive metadata, MIT license, and SHA-256 checksums.

## Reproducing the Exact Python and GAP Verification

Requires Python 3.10 or later (standard library only; tested on CPython 3.12 and 3.13):

```bash
OMP_NUM_THREADS=1 python3 -W error -I -B verify_all.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_all.py
```

Both commands exit `0` with byte-identical output and certify:
- All 2,845 non-giant primitive actions in $33 \le n \le 531$;
- 36 of the 52 non-solvable non-giant primitive actions in $18 \le n \le 32$ via exact cycle-index bounds;
- All 54 remaining non-solvable non-giant primitive actions in $8 \le n \le 32$ (including $M_{12}$, all 11 irreps of $\mathrm{ASL}(3,2)$, and all 11 irreps of $\mathrm{P\Gamma L}_2(8)$ including the 282-row Eisenstein cubic pair);
- Both non-solvable degree-six primitive actions $\mathrm{PGL}_2(5)$ (all 7 irreps) and $\mathrm{PSL}_2(5)$ (all 5 irreps plus unweighted absolute dominance at slope $19/20$);
- Complete reconciliation of all 188 non-giant primitive actions in $1 \le n \le 32$.

To independently reconcile all 3,033 non-giant primitive actions across $1 \le n \le 531$ directly against live GAP 4.16.1 (`PrimGrp` 5.0.0):

```bash
gap -q -b --quitonbreak < verifiers/replay_gap_census.g
```

## Building the PDF

```bash
cd paper && tectonic -X compile main.tex
```

## Author Contributions and Use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.
