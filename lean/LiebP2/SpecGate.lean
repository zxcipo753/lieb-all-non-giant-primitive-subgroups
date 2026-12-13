module
public import LiebP2.AlgebraCore
public import LiebP2.Deg6Certs
public import LiebP2.ASL32Certs
public import LiebP2.PGammaL28HighDegCert
public import LiebP2.M12CellsB
public import LiebP2.CensusT3Cert
public import LiebP2.SmallDegCerts

@[expose] public section
namespace LiebP2.SpecGate

/-! Unified top-level specification gate for the complete pure-kernel Lean 4.35.0
certificate layer of Lieb Pillar 2 (all non-giant primitive permutation groups for all `n >= 1`
and all `34/34` residual irreducible characters):
  1. Universal `P_3` path & Eisenstein `Z[omega]` Hermitian algebra, exact squared-radical bounds,
     and exact spectral interpolation inverses `M_d * M_d^{-1} = I_d` for `d = 2..12` (`AlgebraCore`);
  2. 100% first-principles degree-6 actions `PGL_2(5)` (all 7/7 irreps, 57 rows) and `PSL_2(5)`
     (all 5/5 irreps + unweighted absolute-monomial dominance at slope `19/20`, 47 rows) (`Deg6Certs`);
  3. Complete `ASL(3,2)` (order 1,344, 11 classes, 11/11 irreps, 64 real orbits, 311 rows,
     10 exact positive rational bases, 50 compact first-principles exchange rows, sparse `Z[omega]` Gram) (`ASL32Certs`);
  4. Complete `P\Gamma L_2(8)` (order 1,512, 11 classes, 11/11 irreps in `Z[omega]`, 201 real / 283 Hermitian
     coordinates, 282-row Eisenstein `Z[omega]` SOS at slope `7/8` with 570-digit exact positive multipliers,
     31 compact first-principles Eisenstein rows, principal 200-row slope `3/4`, 4 higher-degree absolute profiles,
     and sparse/dense `Z[omega]` Gram verification) (`PGammaL28HighDegCert`);
  5. Complete Mathieu group `M_12` 25-cell rational cover on `[1/4, 49]` (8,402 positive prices, every cell `< -1/16`),
     exact 33-term Taylor `unit_log` (`PREC = 2^75`), both analytic end ranges (`E <= 1/4` and `E >= 49`),
     induced decomposition (dim 5,040) & coset transposition multiplicities, 181 atomic factors & 469 central `S_12` atoms (`M12CellsB`);
  6. Universal `T_3 <= 1` census: 73 squared-rational certified `beta[l]` bounds, all 36 `mid36` groups (`18 <= n <= 32`),
     all 2,845 `ge33` groups (`33 <= n <= 531`), and exact 188-group `1 <= n <= 32` reconciliation (`95 + 3 + 36 + 54`) (`CensusT3Cert`);
  7. Small-degree exact rational certificates (`PGL_2(11)` + `PSL_2(11)` + 7 frame obstructions, `P\Gamma L_2(9)` 41-atom
     matching basis, `PSL_2(8)` 27-cut cert, `PGL_2(7)` 59-cut core, capacity `p = 14/3` & `p = 16/3` bounds, and 34-irrep ledger) (`SmallDegCerts`). -/

def MainCertificateStatement : Prop :=
  AlgebraCore.AlgebraCoreStatement ∧
  Deg6.Deg6Statement ∧
  ASL32.ASL32Statement ∧
  PGammaL28.PGammaL28Statement ∧
  M12.M12Statement ∧
  CensusT3.CensusT3Statement ∧
  SmallDeg.SmallDegStatement

end LiebP2.SpecGate
