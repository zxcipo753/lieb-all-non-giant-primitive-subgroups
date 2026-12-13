module
public import LiebP2.ASL32Rows

@[expose] public section
namespace LiebP2.ASL32

open AlgebraCore PermGroupCore GroupFast

def aslVerifyBasisSigned0 : Bool :=
  let (td, d, tr) := computeSignedTargetFast aslOrbits aslOrbitsTree aslClassIdOfG (aslCharTable.toList.getD 0 #[]) aslGroupOrbitWits aslBasis0_slope.1 aslBasis0_slope.2 false
  verifyPositiveIdentityFast 9 64 311 aslRowsTree aslBasis0_rows aslBasis0_weights aslBasis0_den td d tr

def aslVerifyBasisAbs1 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast aslOrbits aslClassIdOfG aslBasis1_profile aslGroupOrbitWits aslBasis1_slope.1 aslBasis1_slope.2 aslBasis1_budgetOrbs
  verifyPositiveAbsIdentityFast 9 64 311 aslBasis1_budgetOrbs aslRowsTree aslBasis1_rows aslBasis1_weights aslBasis1_den td d tr

def aslVerifyBasisAbs2 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast aslOrbits aslClassIdOfG aslBasis2_profile aslGroupOrbitWits aslBasis2_slope.1 aslBasis2_slope.2 aslBasis2_budgetOrbs
  verifyPositiveAbsIdentityFast 9 64 311 aslBasis2_budgetOrbs aslRowsTree aslBasis2_rows aslBasis2_weights aslBasis2_den td d tr

def aslVerifyBasisAbs3 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast aslOrbits aslClassIdOfG aslBasis3_profile aslGroupOrbitWits aslBasis3_slope.1 aslBasis3_slope.2 aslBasis3_budgetOrbs
  verifyPositiveAbsIdentityFast 9 64 311 aslBasis3_budgetOrbs aslRowsTree aslBasis3_rows aslBasis3_weights aslBasis3_den td d tr

def aslVerifyBasisAbs4 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast aslOrbits aslClassIdOfG aslBasis4_profile aslGroupOrbitWits aslBasis4_slope.1 aslBasis4_slope.2 aslBasis4_budgetOrbs
  verifyPositiveAbsIdentityFast 9 64 311 aslBasis4_budgetOrbs aslRowsTree aslBasis4_rows aslBasis4_weights aslBasis4_den td d tr

def aslVerifyBasisAbs5 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast aslOrbits aslClassIdOfG aslBasis5_profile aslGroupOrbitWits aslBasis5_slope.1 aslBasis5_slope.2 aslBasis5_budgetOrbs
  verifyPositiveAbsIdentityFast 9 64 311 aslBasis5_budgetOrbs aslRowsTree aslBasis5_rows aslBasis5_weights aslBasis5_den td d tr

def aslVerifyBasisAbs6 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast aslOrbits aslClassIdOfG aslBasis6_profile aslGroupOrbitWits aslBasis6_slope.1 aslBasis6_slope.2 aslBasis6_budgetOrbs
  verifyPositiveAbsIdentityFast 9 64 311 aslBasis6_budgetOrbs aslRowsTree aslBasis6_rows aslBasis6_weights aslBasis6_den td d tr

def aslVerifyBasisAbs7 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast aslOrbits aslClassIdOfG aslBasis7_profile aslGroupOrbitWits aslBasis7_slope.1 aslBasis7_slope.2 aslBasis7_budgetOrbs
  verifyPositiveAbsIdentityFast 9 64 311 aslBasis7_budgetOrbs aslRowsTree aslBasis7_rows aslBasis7_weights aslBasis7_den td d tr

def aslVerifyBasisAbs8 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast aslOrbits aslClassIdOfG aslBasis8_profile aslGroupOrbitWits aslBasis8_slope.1 aslBasis8_slope.2 aslBasis8_budgetOrbs
  verifyPositiveAbsIdentityFast 9 64 311 aslBasis8_budgetOrbs aslRowsTree aslBasis8_rows aslBasis8_weights aslBasis8_den td d tr

def aslVerifyBasisAbs9 : Bool :=
  let (td, d, tr) := computeAbsoluteTargetFast aslOrbits aslClassIdOfG aslBasis9_profile aslGroupOrbitWits aslBasis9_slope.1 aslBasis9_slope.2 aslBasis9_budgetOrbs
  verifyPositiveAbsIdentityFast 9 64 311 aslBasis9_budgetOrbs aslRowsTree aslBasis9_rows aslBasis9_weights aslBasis9_den td d tr

theorem asl_b0_ok : aslVerifyBasisSigned0 = true := by decide +kernel
theorem asl_b1_ok : aslVerifyBasisAbs1 = true := by decide +kernel
theorem asl_b2_ok : aslVerifyBasisAbs2 = true := by decide +kernel
theorem asl_b3_ok : aslVerifyBasisAbs3 = true := by decide +kernel
theorem asl_b4_ok : aslVerifyBasisAbs4 = true := by decide +kernel
theorem asl_b5_ok : aslVerifyBasisAbs5 = true := by decide +kernel
theorem asl_b6_ok : aslVerifyBasisAbs6 = true := by decide +kernel
theorem asl_b7_ok : aslVerifyBasisAbs7 = true := by decide +kernel
theorem asl_b8_ok : aslVerifyBasisAbs8 = true := by decide +kernel
theorem asl_b9_ok : aslVerifyBasisAbs9 = true := by decide +kernel

theorem asl_bases_0_to_4_ok :
    aslVerifyBasisSigned0 = true ∧ aslVerifyBasisAbs1 = true ∧ aslVerifyBasisAbs2 = true ∧
    aslVerifyBasisAbs3 = true ∧ aslVerifyBasisAbs4 = true :=
  ⟨asl_b0_ok, asl_b1_ok, asl_b2_ok, asl_b3_ok, asl_b4_ok⟩

theorem asl_bases_5_to_9_ok :
    aslVerifyBasisAbs5 = true ∧ aslVerifyBasisAbs6 = true ∧ aslVerifyBasisAbs7 = true ∧
    aslVerifyBasisAbs8 = true ∧ aslVerifyBasisAbs9 = true :=
  ⟨asl_b5_ok, asl_b6_ok, asl_b7_ok, asl_b8_ok, asl_b9_ok⟩

def ASL32Statement : Prop :=
  (buildASL32 = aslGroupLit ∧
   verifyGroupLawHeader 8 1344 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs false = true ∧
   verifyGroupClosedSlice 8 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs 0 448 = true ∧
   verifyGroupClosedSlice 8 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs 448 448 = true ∧
   verifyGroupClosedSlice 8 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs 896 448 = true ∧
   verifyDoubleTransitive 8 aslGroupLit = true ∧
   (aslGroupLit.toList.map fun (h, _) => (P8.ofPacked h, P8.ofPacked (invPacked8 h))).toArray = aslGroupP8) ∧
  (aslVerifyCycleHist = true ∧
   verifyClassInvarAndCounts 8 aslGroupLit aslGroupTree aslPToClsBST aslGenIdxs aslClassReps aslClassIdOfG = true ∧
   (computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 19088743 = aslStructK_0 ∧ computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 19092598 = aslStructK_1 ∧ computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 20080468 = aslStructK_2 ∧ computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 21325603 = aslStructK_3 ∧ computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 38154613 = aslStructK_4 ∧ computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 38164243 = aslStructK_5 ∧ computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 271733878 = aslStructK_6 ∧ computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 271738693 = aslStructK_7 ∧ computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 272983858 = aslStructK_8 ∧ computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 305157748 = aslStructK_9 ∧ computeStructKOne 8 aslGroupLit aslPToClsBST aslClassIdOfG 306643798 = aslStructK_10) ∧
   verifyCharTableFromStruct 8 1344 aslPToClsBST aslClassReps aslStructKList (-1) (-2) true aslCharTable = true ∧
   verifyGroupOrbitWitnessesFast 8 1344 64 aslGroupLit aslGroupTree aslOrbitsTree aslGroupOrbitWits = true) ∧
  (verifyOrbitTotals 8 64 4 aslShapes aslOrbits = true ∧
   verifyOrbitRange8P8 aslGroupP8 aslShapes aslOrbits 0 8 = true ∧
   verifyOrbitRange8P8 aslGroupP8 aslShapes aslOrbits 8 8 = true ∧
   verifyOrbitRange8P8 aslGroupP8 aslShapes aslOrbits 16 16 = true ∧
   verifyOrbitRange8P8 aslGroupP8 aslShapes aslOrbits 32 16 = true ∧
   verifyOrbitRange8P8 aslGroupP8 aslShapes aslOrbits 48 16 = true) ∧
  (aslRows.size = 311 ∧ aslCentralSpecs.length = 37 ∧ aslInvSpecs.length = 2 ∧ aslVerifyCentralInv = true) ∧
  (aslRouteSpecs.length = 25 ∧ verifyRouteListFast 8 1344 64 aslGroupTree aslOrbitsTree aslRowsTree aslRouteSpecs = true) ∧
  (aslExchangeSpecs.length = 247 ∧ aslVerifyExchangeSpecs = true ∧
   verifySparseGramAndRowsFast 8 1344 aslGroupTree aslOrbits aslOrbitsTree aslGramCyc aslGramStats.1 aslGramStats.2.1 aslGramStats.2.2 aslGramMonWits false aslRows = true) ∧
  (aslVerifyCompactExchange = true) ∧
  (aslVerifyBasisSigned0 = true ∧ aslVerifyBasisAbs1 = true ∧ aslVerifyBasisAbs2 = true ∧ aslVerifyBasisAbs3 = true ∧ aslVerifyBasisAbs4 = true) ∧
  (aslVerifyBasisAbs5 = true ∧ aslVerifyBasisAbs6 = true ∧ aslVerifyBasisAbs7 = true ∧ aslVerifyBasisAbs8 = true ∧ aslVerifyBasisAbs9 = true)

theorem asl32_verified : ASL32Statement :=
  ⟨asl_group_ok, asl_chars_and_hist_ok,
   ⟨asl_orbits_totals_ok, asl_orbits_s0a_ok, asl_orbits_s0b_ok, asl_orbits_s1_ok, asl_orbits_s2_ok, asl_orbits_s3_ok⟩,
   asl_central_and_inv_ok, asl_route_25_ok, asl_exchange_specs_and_gram_ok, asl_compact_exchange_ok,
   asl_bases_0_to_4_ok, asl_bases_5_to_9_ok⟩

end LiebP2.ASL32
