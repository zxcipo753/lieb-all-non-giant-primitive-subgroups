# All-character permanental dominance for every non-giant primitive permutation group

**Authors:** Peiwei Wu (ORCID [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)) and Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`, ORCID [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485))

**Version:** `2.0.0` (December 11, 2026)

---

## Overview

This repository accompanies the preprint *All-character permanental dominance for every non-giant primitive permutation group* (`paper/main.tex`, compiled PDF `paper/main.pdf`) and contains the complete exact-rational verification suite (`verify_all.py`, `verifiers/`).

We prove that for every degree $n \ge 1$, every non-giant primitive permutation group $G \le S_n$ ($A_n \not\le G$), every irreducible complex character $\chi \in \operatorname{Irr}(G)$, and every complex Hermitian positive semidefinite $n \times n$ matrix $A$,
$$d_G^\chi(A) := \sum_{g \in G} \chi(g)\prod_{i=1}^n a_{i, g(i)} \le \chi(1)\operatorname{per}(A),$$
with equality for positive definite $A$ if and only if $A$ is diagonal (Theorem A).

Combining our finite completion of degrees $8 \le n \le 531$ (all 2,845 non-giant primitive actions in $33 \le n \le 531$ together with all 90 non-solvable non-giant primitive actions in $8 \le n \le 32$) and our self-contained exact character certificates for all 34 irreducible characters across the four residual actions $(\mathrm{ASL}(3,2), 8)$, $(\mathrm{P\Gamma L}_2(8), 9)$, $(\mathrm{PGL}_2(5), 6)$, and $(\mathrm{PSL}_2(5), 6)$ with prior large-degree ($n \ge 532$), solvable primitive, and degree-seven $\mathrm{GL}_3(2)$ bounds—without relying on any external $S_6$ subgroup preprint—we also establish Theorem B:
- Outside the three permutation-equivalence classes $\mathcal{E} = \{(\mathrm{PGL}_2(5), 6),\; (\mathrm{ASL}(3,2), 8),\; (\mathrm{P\Gamma L}_2(8), 9)\}$, unweighted absolute-monomial dominance $\sum_{g \in G} |m_g(A)| \le \operatorname{per}(A)$ and unitary vector-state dominance $\sum_{g \in G} m_g(A)\rho(g) \preceq \operatorname{per}(A)\,I$ hold for every finite-dimensional unitary representation $\rho$ of $G$—including all five simple Mathieu groups in their natural actions ($M_{11}, M_{12}, M_{22}, M_{23}, M_{24}$), the twelve-point action of $M_{11}$, the extension $M_{22}{:}2$, $\mathrm{O}_7(2)$, $\mathrm{ASL}(5,2)$, $\mathrm{AGL}(4,2)$, $\mathrm{P\Gamma L}_2(9)$, and now also $(\mathrm{PSL}_2(5), 6)$ via the exact unweighted bound $20\sum_{g \in \mathrm{PSL}_2(5)} |m_g(A)| \le 19\operatorname{per}(A) + \prod_i a_{ii}$.
- For the two conjugate cubic characters $\xi, \bar\xi$ of $\mathrm{P\Gamma L}_2(8)$ in degree nine, an exact 282-row positive decomposition (279 Eisenstein- and real-weighted Hermitian exchange squared norms plus three central block polynomials) on all 283 Hermitian orbit coordinates certifies $8d_G^\chi(A) \le 7\operatorname{per}(A) + \prod_i a_{ii}$.
- Within $\mathcal{E}$, all 23 nonlinear irreducible characters ($\chi(1) > 1$) satisfy the strictly stronger weighted absolute-monomial bound $\sum_{g \in G} |\chi(g)|\,|m_g(A)| \le \chi(1)[D(A) + \alpha(\operatorname{per}(A) - D(A))]$ with explicit certified rational slope $\alpha < 1$, and all six linear characters in $\mathcal{E}$ satisfy exact signed certificates with $\alpha < 1$; combined with the five characters of $\mathrm{PSL}_2(5)$, this yields strict dominance on every positive-diagonal non-diagonal Hermitian PSD matrix (including singular matrices) across all 34 residual characters.

## Contents

- `paper/main.tex` — Complete LaTeX source of the manuscript.
- `paper/main.pdf` — Compiled PDF (built with Tectonic, zero warnings / zero overfull or underfull boxes).
- `verify_all.py` — Master verification driver (requires Python 3.10 or later, standard library only; verifies stdlib-only imports, zero `ast.Assert` statements, zero floating-point literals, and zero dynamic code execution across all 20 Python files, and executes all 19 standalone verifiers).
- `verifiers/` — All 19 standalone exact-rational Python verifiers (including `cert_asl32_allchars.py`, `cert_pgammal28_highdeg.py`, `cert_pgammal28_cubic.py`, and `cert_pgl25_psl25_allchars.py`), compressed GAP 4.16.1 `PrimGrp` 5.0.0 catalogue data (`primgrp_ge33_and_mid_data.json.gz`), the 54-action census ledger (`census_54.json`), two exact dual-certificate JSON tables for $\mathrm{PGL}_2(7)$ and $\mathrm{PSL}_2(8)$, the deterministic GAP reconciliation manifest (`replay_gap_manifest.g`, tied byte-for-byte to the compressed catalogue data by `cert_ge33_and_mid.py`), and the independent GAP 4.16.1 full-reconciliation script (`replay_gap_census.g`).
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `SHA256SUMS.txt` — Citation, archive metadata, MIT license, and SHA-256 checksums.

## Reproducing the Exact Verification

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

To independently reconcile all 3,033 non-giant primitive actions across $1 \le n \le 531$ (exact IDs, orders, solvability, 1,885 affine types, 228 moment rank/transitivity bounds, all 113 direct sorted cycle-type histograms via `ConjugacyClasses`, all 16 projective-motion actions, explicit $S_n$-conjugacy for all 56 subset actions and all 7 matrix ambient actions, exact 75-ID Cartesian grid invariance into $S_m \wr S_2$, all 18 capacity bases, and all 8 small-degree hereditary inclusions) directly against live GAP 4.16.1 (`PrimGrp` 5.0.0):

```bash
gap -q -b --quitonbreak < verifiers/replay_gap_census.g
```

## Building the PDF

```bash
cd paper && tectonic -X compile main.tex
```
