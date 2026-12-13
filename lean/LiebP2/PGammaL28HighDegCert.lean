module
public import LiebP2.PGammaL28CubicCert

@[expose] public section
namespace LiebP2.PGammaL28

open AlgebraCore PermGroupCore GroupFast

def pgHdTarget0 : Nat × Nat × FIntTree :=
  computeSignedTargetFast pgOrbits pgOrbitsTree pgClassIdOfG (pgCharTable.toList.getD 0 #[]) pgGroupOrbitWits pgHdBasis0_slope.1 pgHdBasis0_slope.2 false

def pgHdVerifyPrincipal0 : Bool :=
  pgHdTarget0.2.1 == 201 &&
  pgVerifyPositiveMeta 201 298 pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0.1 pgHdTarget0.2.1 &&
  pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 0 34 &&
  pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 34 68 &&
  pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 68 102 &&
  pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 102 136 &&
  pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 136 170 &&
  pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 170 201

def pgHdVerifyAbs1 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast pgOrbits pgClassIdOfG pgHdBasis1_profile pgGroupOrbitWits pgHdBasis1_slope.1 pgHdBasis1_slope.2 pgHdBasis1_budgetOrbs
  verifyPositiveAbsIdentityFast 9 201 298 pgHdBasis1_budgetOrbs pgHdRowsTree pgHdBasis1_rows pgHdBasis1_weights pgHdBasis1_den td d tr

def pgHdVerifyAbs2 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast pgOrbits pgClassIdOfG pgHdBasis2_profile pgGroupOrbitWits pgHdBasis2_slope.1 pgHdBasis2_slope.2 pgHdBasis2_budgetOrbs
  verifyPositiveAbsIdentityFast 9 201 298 pgHdBasis2_budgetOrbs pgHdRowsTree pgHdBasis2_rows pgHdBasis2_weights pgHdBasis2_den td d tr

def pgHdVerifyAbs3 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast pgOrbits pgClassIdOfG pgHdBasis3_profile pgGroupOrbitWits pgHdBasis3_slope.1 pgHdBasis3_slope.2 pgHdBasis3_budgetOrbs
  verifyPositiveAbsIdentityFast 9 201 298 pgHdBasis3_budgetOrbs pgHdRowsTree pgHdBasis3_rows pgHdBasis3_weights pgHdBasis3_den td d tr

def pgHdVerifyAbs4 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast pgOrbits pgClassIdOfG pgHdBasis4_profile pgGroupOrbitWits pgHdBasis4_slope.1 pgHdBasis4_slope.2 pgHdBasis4_budgetOrbs
  verifyPositiveAbsIdentityFast 9 201 298 pgHdBasis4_budgetOrbs pgHdRowsTree pgHdBasis4_rows pgHdBasis4_weights pgHdBasis4_den td d tr

theorem pg_hd_p0_meta_ok :
    pgHdBasis0_slope = (3, 4) ∧ pgHdBasis0_rows.length = 200 ∧ pgHdTarget0.2.1 = 201 ∧
    pgVerifyPositiveMeta 201 298 pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0.1 pgHdTarget0.2.1 = true := by
  decide +kernel

theorem pg_hd_p0_slab0_ok : pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 0 34 = true := by decide +kernel
theorem pg_hd_p0_slab1_ok : pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 34 68 = true := by decide +kernel
theorem pg_hd_p0_slab2_ok : pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 68 102 = true := by decide +kernel
theorem pg_hd_p0_slab3_ok : pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 102 136 = true := by decide +kernel
theorem pg_hd_p0_slab4_ok : pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 136 170 = true := by decide +kernel
theorem pg_hd_p0_slab5_ok : pgVerifyPositiveSlab pgHdRowsTree pgHdBasis0_rows pgHdBasis0_weights pgHdBasis0_den pgHdTarget0 170 201 = true := by decide +kernel

theorem pg_principal_200_ok :
    pgHdBasis0_slope = (3, 4) ∧ pgHdBasis0_rows.length = 200 ∧ pgHdVerifyPrincipal0 = true :=
  ⟨pg_hd_p0_meta_ok.1, pg_hd_p0_meta_ok.2.1,
   by
     unfold pgHdVerifyPrincipal0
     rw [pg_hd_p0_meta_ok.2.2.2, pg_hd_p0_meta_ok.2.2.1,
         pg_hd_p0_slab0_ok, pg_hd_p0_slab1_ok, pg_hd_p0_slab2_ok,
         pg_hd_p0_slab3_ok, pg_hd_p0_slab4_ok, pg_hd_p0_slab5_ok]
     rfl⟩

theorem pg_hd_abs1_ok : pgHdVerifyAbs1 = true := by decide +kernel
theorem pg_hd_abs2_ok : pgHdVerifyAbs2 = true := by decide +kernel
theorem pg_hd_abs3_ok : pgHdVerifyAbs3 = true := by decide +kernel
theorem pg_hd_abs4_ok : pgHdVerifyAbs4 = true := by decide +kernel

theorem pg_highdeg_abs_4_profiles_ok :
    pgHdVerifyAbs1 = true ∧ pgHdVerifyAbs2 = true ∧ pgHdVerifyAbs3 = true ∧ pgHdVerifyAbs4 = true :=
  ⟨pg_hd_abs1_ok, pg_hd_abs2_ok, pg_hd_abs3_ok, pg_hd_abs4_ok⟩

def PGammaL28Statement : Prop :=
  (buildPGammaL28 = pgGroupLit ∧
   verifyGroupLawHeader 9 1512 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs false = true ∧
   verifyGroupClosedSlice 9 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs 0 504 = true ∧
   verifyGroupClosedSlice 9 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs 504 504 = true ∧
   verifyGroupClosedSlice 9 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs 1008 504 = true ∧
   verifyDoubleTransitive 9 pgGroupLit = true ∧
   (pgGroupLit.toList.map fun (h, _) => (P9.ofPacked h, P9.ofPacked (invPacked9 h))).toArray = pgGroupP9) ∧
  (pgVerifyFrobeniusClasses = true ∧
   verifyClassInvarAndCounts 9 pgGroupLit pgGroupTree pgPToClsBST pgGenIdxs pgClassReps pgClassIdOfG = true ∧
   (computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 305419896 = pgStructK_0 ∧ computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 308758611 = pgStructK_1 ∧ computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 310735686 = pgStructK_2 ∧ computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 325612581 = pgStructK_3 ∧ computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 558393141 = pgStructK_4 ∧ computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 559297671 = pgStructK_5 ∧ computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 561218916 = pgStructK_6 ∧ computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 4838488131 = pgStructK_7 ∧ computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 4889543766 = pgStructK_8 ∧ computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 4904415366 = pgStructK_9 ∧ computeStructKOne 9 pgGroupLit pgPToClsBST pgClassIdOfG 4905731376 = pgStructK_10) ∧
   verifyCharTableFromStruct 9 1512 pgPToClsBST pgClassReps pgStructKList (-1) (-1) true pgCharTable = true ∧
   verifyGroupOrbitWitnessesFast 9 1512 201 pgGroupLit pgGroupTree pgOrbitsTree pgGroupOrbitWits = true) ∧
  (verifyOrbitTotals 9 201 82 pgShapes pgOrbits = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 0 6 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 6 6 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 12 13 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 25 12 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 37 12 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 49 12 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 61 14 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 75 14 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 89 14 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 103 14 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 117 14 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 131 14 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 145 14 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 159 14 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 173 14 = true ∧
   verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 187 14 = true) ∧
  (pgCuRows.size = 282 ∧ pgCuCentralSpecs.length = 3 ∧ pgCuExchangeSpecs.length = 279 ∧
   (pgCuExchangeSpecs.countP fun t => t.2.2.2.2.2.2.2.2.1.any (· != 0)) = 230 ∧
   (pgCuExchangeSpecs.countP fun t => t.2.2.2.2.2.2.2.2.1.all (· == 0)) = 49 ∧
   pgCuVerifyCentralAndSpecs = true) ∧
  (pgCuVerifyCompactSplits = true ∧
   verifySparseGramAndRowsFast 9 1512 pgGroupTree pgOrbits pgOrbitsTree pgGramCyc pgGramStats.1 pgGramStats.2.1 pgGramStats.2.2 pgGramMonWits true pgCuRows = true) ∧
  (pgHdRows.size = 298 ∧ pgHdCentralSpecs.length = 63 ∧ pgHdInvSpecs.length = 4 ∧ pgHdRouteSpecs.length = 26 ∧ pgHdExchangeSpecs.length = 205 ∧
   pgHdVerifyCentralInvSpecs = true) ∧
  (verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree pgHdRouteSpecs = true ∧
   verifySparseGramAndRowsFast 9 1512 pgGroupTree pgOrbits pgOrbitsTree pgGramCyc pgGramStats.1 pgGramStats.2.1 pgGramStats.2.2 pgGramMonWits false pgHdRows = true) ∧
  (pgCuBasis0_slope = (7, 8) ∧ pgCuBasis0_rows.length = 282 ∧ pgCuBasis0_weights.length = 282 ∧
   pgCubicVerifyConjugatePair = true ∧ pgCubicVerify282Identity = true ∧ pgCubicDenseGramCheck) ∧
  (pgHdBasis0_slope = (3, 4) ∧ pgHdBasis0_rows.length = 200 ∧ pgHdVerifyPrincipal0 = true) ∧
  (pgHdVerifyAbs1 = true ∧ pgHdVerifyAbs2 = true ∧ pgHdVerifyAbs3 = true ∧ pgHdVerifyAbs4 = true)

theorem pgammal28_verified : PGammaL28Statement :=
  ⟨pg_group_ok, pg_chars_ok,
   ⟨pg_orbits_totals_ok, pg_orbits_s00_ok, pg_orbits_s01_ok, pg_orbits_s02_ok, pg_orbits_s03_ok,
    pg_orbits_s04_ok, pg_orbits_s05_ok, pg_orbits_s06_ok, pg_orbits_s07_ok, pg_orbits_s08_ok,
    pg_orbits_s09_ok, pg_orbits_s10_ok, pg_orbits_s11_ok, pg_orbits_s12_ok, pg_orbits_s13_ok,
    pg_orbits_s14_ok, pg_orbits_s15_ok⟩,
   pg_cubic_central_and_specs_ok, pg_cubic_compact_splits_and_gram_ok,
   pg_highdeg_central_inv_specs_ok, pg_highdeg_route_26_and_gram_ok,
   pg_cubic_eisenstein_282_sos_ok, pg_principal_200_ok, pg_highdeg_abs_4_profiles_ok⟩

end LiebP2.PGammaL28
