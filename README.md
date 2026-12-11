# Principal permanental dominance for every non-giant primitive permutation group

**Authors:** Peiwei Wu (ORCID [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)) and Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`, ORCID [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485))

**Version:** `1.0.0` (December 11, 2026)

---

## Overview

This repository accompanies the preprint *Principal permanental dominance for every non-giant primitive permutation group* (`paper/main.tex`, compiled 32-page PDF `paper/main.pdf`) and contains the complete exact-rational verification suite (`verify_all.py`, `verifiers/`).

We prove that for every degree $n \ge 1$, every non-giant primitive permutation group $G \le S_n$ ($A_n \not\le G$), and every complex Hermitian positive semidefinite $n \times n$ matrix $A$,
$$\operatorname{per}_G(A) := \sum_{g \in G} \prod_{i=1}^n a_{i, g(i)} \le \operatorname{per}(A),$$
with equality for positive definite $A$ if and only if $A$ is diagonal (Theorem A).

Combining our finite completion of degrees $8 \le n \le 531$ (all 2,845 non-giant primitive actions in $33 \le n \le 531$ together with all 90 non-solvable non-giant primitive actions in $8 \le n \le 32$) with prior large-degree ($n \ge 532$), solvable primitive, and small-degree ($n \le 7$) results, we also obtain Theorem B:
- Outside $\mathcal{E} = \{(\mathrm{ASL}(3,2), 8),\; (\mathrm{P\Gamma L}_2(8), 9)\}$, normalized irreducible character dominance $d_G^\chi(A)/\chi(1) \le \operatorname{per}(A)$ holds for every $\chi \in \operatorname{Irr}(G)$.
- Outside $\mathcal{E} \cup \mathcal{F}$, where $\mathcal{F} = \{(\mathrm{PSL}_2(5), 6),\; (\mathrm{PGL}_2(5), 6)\}$, the strictly stronger absolute-monomial dominance $\sum_{g \in G} |\prod_{i=1}^n a_{i,g(i)}| \le \operatorname{per}(A)$ (and hence the unitary vector-state inequality $\sum_{g \in G} m_g(A)\rho(g) \preceq \operatorname{per}(A)\,I$) holds—including all five natural Mathieu actions ($M_{11}$ on 11 and 12 points, $M_{12}$, $M_{22}{:}2$, $M_{23}$, $M_{24}$), $\mathrm{O}_7(2)$, $\mathrm{ASL}(5,2)$, $\mathrm{AGL}(4,2)$, and $\mathrm{P\Gamma L}_2(9)$.
- For both actions in $\mathcal{E}$, we prove exact zero-residual positive decompositions ($8\operatorname{per}_{\mathrm{ASL}(3,2)}(A) \le 7\operatorname{per}(A) + \prod_i a_{ii}$ on 64 real orbits and $4\operatorname{per}_{\mathrm{P\Gamma L}_2(8)}(A) \le 3\operatorname{per}(A) + \prod_i a_{ii}$ on 201 real orbits), yielding strict principal dominance for every non-diagonal positive-diagonal Hermitian PSD matrix, including singular matrices.

## Contents

- `paper/main.tex` — Complete LaTeX source of the manuscript.
- `paper/main.pdf` — Compiled 32-page PDF (built with Tectonic, zero warnings / zero overfull or underfull boxes).
- `verify_all.py` — Master verification driver (requires Python 3.10 or later, standard library only; verifies zero `ast.Assert` statements across all 18 Python files and executes all 17 standalone verifiers).
- `verifiers/` — All 17 standalone exact-rational Python verifiers, compressed GAP 4.16.1 `PrimGrp` 5.0.0 catalogue data (`primgrp_ge33_and_mid_data.json.gz`), the 54-action census ledger (`census_54.json`), two exact dual-certificate JSON tables for $\mathrm{PGL}_2(7)$ and $\mathrm{PSL}_2(8)$, and the independent GAP 4.16.1 catalogue/embedding replay script (`replay_gap_census.g`).
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `SHA256SUMS.txt` — Citation, archive metadata, MIT license, and SHA-256 checksums.

## Reproducing the Exact Verification

Requires Python 3.10 or later (standard library only; tested on CPython 3.12 and 3.13):

```bash
python3 -I -B verify_all.py
python3 -O -I -B verify_all.py
```

Both commands exit `0` with byte-identical output and certify:
- All 2,845 non-giant primitive actions in $33 \le n \le 531$;
- 36 of the 52 non-solvable non-giant primitive actions in $18 \le n \le 32$ via exact cycle-index bounds;
- All 54 remaining non-solvable non-giant primitive actions in $8 \le n \le 32$ via 16 dedicated exact-rational certificates (including the 3-second exact rational cover of $M_{12}$ across all $P \ge 1$ and both exact zero-residual signed orbit identities for $\mathrm{ASL}(3,2)$ and $\mathrm{P\Gamma L}_2(8)$);
- Complete reconciliation of all 188 non-giant primitive actions in $1 \le n \le 32$.

To independently replay the GAP 4.16.1 (`PrimGrp` 5.0.0) catalogue counts across $1 \le n \le 531$, all 18 capacity bases, all 75 Cartesian product embeddings into $S_m \wr S_2$, all 7 matrix ambient actions, and the small-degree hereditary inclusions:

```bash
gap -q -b --quitonbreak < verifiers/replay_gap_census.g
```

## Building the PDF

```bash
cd paper && tectonic -X compile main.tex
```
