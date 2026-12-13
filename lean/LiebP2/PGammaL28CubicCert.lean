module
public import LiebP2.PGammaL28Rows

@[expose] public section
namespace LiebP2.PGammaL28

open AlgebraCore PermGroupCore GroupFast

/-! Exact 282-row Eisenstein `Z[omega]` SOS identity & strict positivity on all 283 Hermitian
    coordinates of `P\Gamma L_2(8)` (`chi_1 = omega, chi_2 = omega-bar`, slope `7/8`, exact 570-digit
    positive rational multipliers), plus conjugate-pair symmetry and dense complex Gram check. -/

def pgCubicVerifyConjugatePair : Bool :=
  let c1 := (pgCharTable.toList.getD 1 #[]).toList
  let c2 := (pgCharTable.toList.getD 2 #[]).toList
  c1.length == 11 && c2.length == 11 &&
  (c1.zip c2).all fun (x, y) => zstar x == y

def pgCuTarget : Nat × Nat × FIntTree :=
  computeSignedTargetFast pgOrbits pgOrbitsTree pgClassIdOfG (pgCharTable.toList.getD 1 #[]) pgGroupOrbitWits pgCuBasis0_slope.1 pgCuBasis0_slope.2 true

def pgBuildRowSlab (lo hi : Nat) (wi : Int) (ents : List (Nat × Int)) : FIntTree :=
  ents.foldl (fun t (c, v) =>
    if lo ≤ c && c < hi && v != 0 then FIntTree.addAt 6 (c - lo) (wi * v) t else t) .zero

def pgSumRowsSlab (rTree : BTree (Nat × Option Nat × List (Nat × Int))) (lo hi : Nat) (pairs : List (Nat × Nat)) : FIntTree :=
  let rec go : Nat → List (Nat × Nat) → FIntTree
    | _, [] => .zero
    | _, [(ri, w)] => pgBuildRowSlab lo hi (Int.ofNat w) (BTree.getD (1, none, []) 9 ri rTree).2.2
    | 0, ps => ps.foldl (fun t (ri, w) =>
        FIntTree.merge t (pgBuildRowSlab lo hi (Int.ofNat w) (BTree.getD (1, none, []) 9 ri rTree).2.2)) .zero
    | f + 1, ps =>
      let h := ps.length / 2
      FIntTree.merge (go f (ps.take h)) (go f (ps.drop h))
  go 10 pairs

def pgVerifyPositiveMeta (dim rowCnt : Nat) (rTree : BTree (Nat × Option Nat × List (Nat × Int)))
    (basisIdxs weights : List Nat) (commonDen targetDen targetDim : Nat) : Bool :=
  if commonDen == 0 || targetDen == 0 || basisIdxs.isEmpty ||
     basisIdxs.length != weights.length || targetDim != dim then false
  else if basisIdxs.eraseDups.length != basisIdxs.length then false
  else
    (basisIdxs.zip weights).all fun (ri, w) =>
      if ri ≥ rowCnt || w == 0 then false
      else
        let (rDen, bOpt, ents) := BTree.getD (0, none, []) 9 ri rTree
        rDen == 1 && bOpt.isNone && ents.all fun (c, v) => c < dim && (c != 0 || v == 0)

def pgVerifyPositiveSlab (rTree : BTree (Nat × Option Nat × List (Nat × Int)))
    (basisIdxs weights : List Nat) (commonDen : Nat) (target : Nat × Nat × FIntTree)
    (lo hi : Nat) : Bool :=
  let tr := pgSumRowsSlab rTree lo hi (basisIdxs.zip weights)
  let tDenI : Int := Int.ofNat target.1
  let cDenI : Int := Int.ofNat commonDen
  (List.range (hi - lo)).all fun k =>
    FIntTree.getAt 6 k tr * tDenI == cDenI * FIntTree.getAt 9 (lo + k) target.2.2

def pgCubicVerify282Identity : Bool :=
  pgCuTarget.2.1 == 283 &&
  pgVerifyPositiveMeta 283 282 pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget.1 pgCuTarget.2.1 &&
  pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 0 36 &&
  pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 36 72 &&
  pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 72 108 &&
  pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 108 144 &&
  pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 144 180 &&
  pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 180 216 &&
  pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 216 252 &&
  pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 252 283

/-- Exact dense complex `Z[omega]` Gram sanity values from `cert_pgammal28_cubic.py`: -/
def pgCubicDenseGramCheck : Prop :=
  let dDiag : Nat := 354468441600
  let pPerm : Nat := 533966109439
  let dXi   : Nat := 354470342515
  let dXib  : Nat := 354475071736
  dDiag < pPerm ∧ 8 * dXi ≤ 7 * pPerm + dDiag ∧ 8 * dXib ≤ 7 * pPerm + dDiag

theorem pg_cu_meta_ok :
    pgCuBasis0_slope = (7, 8) ∧
    pgCuBasis0_rows.length = 282 ∧
    pgCuBasis0_weights.length = 282 ∧
    pgCubicVerifyConjugatePair = true ∧
    pgCuTarget.2.1 = 283 ∧
    pgVerifyPositiveMeta 283 282 pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget.1 pgCuTarget.2.1 = true ∧
    pgCubicDenseGramCheck := by
  unfold pgCubicDenseGramCheck
  decide +kernel

theorem pg_cu_slab0_ok : pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 0 36 = true := by decide +kernel
theorem pg_cu_slab1_ok : pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 36 72 = true := by decide +kernel
theorem pg_cu_slab2_ok : pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 72 108 = true := by decide +kernel
theorem pg_cu_slab3_ok : pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 108 144 = true := by decide +kernel
theorem pg_cu_slab4_ok : pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 144 180 = true := by decide +kernel
theorem pg_cu_slab5_ok : pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 180 216 = true := by decide +kernel
theorem pg_cu_slab6_ok : pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 216 252 = true := by decide +kernel
theorem pg_cu_slab7_ok : pgVerifyPositiveSlab pgCuRowsTree pgCuBasis0_rows pgCuBasis0_weights pgCuBasis0_den pgCuTarget 252 283 = true := by decide +kernel

theorem pg_cubic_eisenstein_282_sos_ok :
    pgCuBasis0_slope = (7, 8) ∧
    pgCuBasis0_rows.length = 282 ∧
    pgCuBasis0_weights.length = 282 ∧
    pgCubicVerifyConjugatePair = true ∧
    pgCubicVerify282Identity = true ∧
    pgCubicDenseGramCheck :=
  ⟨pg_cu_meta_ok.1, pg_cu_meta_ok.2.1, pg_cu_meta_ok.2.2.1, pg_cu_meta_ok.2.2.2.1,
   by
     unfold pgCubicVerify282Identity
     rw [pg_cu_meta_ok.2.2.2.2.2.1, pg_cu_meta_ok.2.2.2.2.1,
         pg_cu_slab0_ok, pg_cu_slab1_ok, pg_cu_slab2_ok, pg_cu_slab3_ok,
         pg_cu_slab4_ok, pg_cu_slab5_ok, pg_cu_slab6_ok, pg_cu_slab7_ok]
     rfl,
   pg_cu_meta_ok.2.2.2.2.2.2⟩

end LiebP2.PGammaL28
