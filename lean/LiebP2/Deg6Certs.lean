module
public import LiebP2.Deg6Data

@[expose] public section
namespace LiebP2.Deg6

open AlgebraCore PermGroupCore

/-! 100% first-principles kernel verification for `PGL_2(5)` (all 7/7 irreps) and
    `PSL_2(5)` (all 5/5 irreps plus unweighted absolute-monomial dominance at slope `19/20`). -/

theorem pgl_group_ok :
    buildPGL25 = pglGroupLit ∧
    verifyGroupLaw 6 120 2 pglGroupLit pglGenIdxs true = true ∧
    verifyDoubleTransitive 6 pglGroupLit = true := by
  decide +kernel

theorem pgl_chars_and_orbits_ok :
    verifyClassesAndCharTable 6 pglGroupLit pglGenIdxs pglClassReps pglClassIdOfG 0 0 false pglCharTable = true ∧
    verifyOrbitTotals 6 19 0 pglShapes pglOrbits = true ∧
    verifyOrbitRange 6 pglGroupLit pglShapes pglOrbits 0 19 = true ∧
    verifyGroupOrbitWitnesses 6 pglGroupLit pglOrbits pglGroupOrbitWits = true ∧
    pglS6WitnessTable.size = 720 ∧
    verifyOrbitWitnessTable 6 pglGroupLit pglOrbits pglS6WitnessTable = true := by
  decide +kernel

def pglVerifyCentralInvRoute : Bool :=
  let rTree := BTree.ofList 9 pglRows.toList
  let cOk := pglCentralSpecs.all fun (ri, word, sn, sd) =>
    verifyCentralRow 6 pglShapes pglOrbits word sn sd (BTree.getD (1, none, []) 9 ri rTree).2.2
  let iOk := pglInvSpecs.all fun (ri, o) =>
    verifyInvolutionRow 6 pglOrbits o (BTree.getD (1, none, []) 9 ri rTree).2.2
  let rOk := verifyRouteList 6 pglGroupLit pglOrbits pglRows pglRouteSpecs
  let exMetaOk := pglExchangeSpecs.all fun (ri, isOrd, b, c, k, e, f, aw, bw, div) =>
    verifyExchangeSpecValid 6 isOrd b c k e f aw bw false div (BTree.getD (1, none, []) 9 ri rTree).2.2
  let covOk := pglCentralSpecs.length + pglInvSpecs.length + pglRouteSpecs.length + pglExchangeSpecs.length == pglRows.size
  cOk && iOk && rOk && exMetaOk && covOk

def pglS6BST : BST (Nat × Bool) := buildWitnessBST pglS6WitnessTable
def pglOrbitsTree : BTree OrbitRec := BTree.ofList 8 pglOrbits.toList
def pglRowsTree : BTree (Nat × Option Nat × List (Nat × Int)) := BTree.ofList 9 pglRows.toList

def pglVerifyAllExchangeX : Bool :=
  (  let sp := (pglExchangeSpecs.filter fun t => ([38] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchX 6 19 19 6 pglOrbitsTree pglS6BST false [0] [1, 2, 3, 4, 5] 1 sp) &&
  (  let sp := (pglExchangeSpecs.filter fun t => ([39] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchX 6 19 19 6 pglOrbitsTree pglS6BST false [0, 1] [2, 3, 4] 2 sp) &&
  (  let sp := (pglExchangeSpecs.filter fun t => ([40, 41] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchX 6 19 19 6 pglOrbitsTree pglS6BST false [0, 1] [2, 3, 4, 5] 1 sp) &&
  (  let sp := (pglExchangeSpecs.filter fun t => ([42, 43, 44, 45, 46, 47, 48, 49] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchX 6 19 19 6 pglOrbitsTree pglS6BST false [0, 1] [2, 3, 4, 5] 2 sp) &&
  (  let sp := (pglExchangeSpecs.filter fun t => ([50, 51, 52, 53, 54, 55] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchX 6 19 19 6 pglOrbitsTree pglS6BST false [0, 1, 2] [3, 4, 5] 2 sp) &&
  (  let sp := (pglExchangeSpecs.filter fun t => ([56] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchX 6 19 19 6 pglOrbitsTree pglS6BST false [0, 1, 2] [3, 4, 5] 3 sp)
def pglVerifyU0 : Bool :=
  let sp := (pglExchangeSpecs.filter fun t => ([32] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchU 6 19 19 6 pglOrbitsTree pglS6BST false [0] [1, 2, 3, 4, 5] 1 sp
def pglVerifyU1 : Bool :=
  let sp := (pglExchangeSpecs.filter fun t => ([33] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchU 6 19 19 6 pglOrbitsTree pglS6BST false [0] [1, 2, 3, 4, 5] 1 sp
def pglVerifyU2 : Bool :=
  let sp := (pglExchangeSpecs.filter fun t => ([34] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchU 6 19 19 6 pglOrbitsTree pglS6BST false [0] [1, 2, 3, 4, 5] 1 sp
def pglVerifyU3 : Bool :=
  let sp := (pglExchangeSpecs.filter fun t => ([35, 36] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchU 6 19 19 6 pglOrbitsTree pglS6BST false [0, 1] [2, 3, 4, 5] 1 sp
def pglVerifyU4 : Bool :=
  let sp := (pglExchangeSpecs.filter fun t => ([37] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pglRowsTree).2.2)
  verifyExchangeBatchU 6 19 19 6 pglOrbitsTree pglS6BST false [0, 1] [2, 3, 4, 5] 2 sp
def pglVerifyAllExchangeU : Bool := pglVerifyU0 && pglVerifyU1 && pglVerifyU2 && pglVerifyU3 && pglVerifyU4

theorem pgl_cir_gram_ok :
    pglRows.size = 57 ∧
    pglVerifyCentralInvRoute = true ∧
    verifySparseGramAndRows 6 pglGroupLit pglOrbits pglGramCyc pglGramStats.1 pglGramStats.2.1 pglGramStats.2.2 pglGramMonWits false pglRows = true := by
  decide +kernel

theorem pgl_ex_x_ok : pglVerifyAllExchangeX = true := by decide +kernel
theorem pgl_ex_u0_ok : pglVerifyU0 = true := by decide +kernel
theorem pgl_ex_u1_ok : pglVerifyU1 = true := by decide +kernel
theorem pgl_ex_u2_ok : pglVerifyU2 = true := by decide +kernel
theorem pgl_ex_u3_ok : pglVerifyU3 = true := by decide +kernel
theorem pgl_ex_u4_ok : pglVerifyU4 = true := by decide +kernel
theorem pgl_ex_u_ok : pglVerifyAllExchangeU = true := by
  simp [pglVerifyAllExchangeU, pgl_ex_u0_ok, pgl_ex_u1_ok, pgl_ex_u2_ok, pgl_ex_u3_ok, pgl_ex_u4_ok]

theorem pgl_all_57_rows_provenance_ok :
    pglRows.size = 57 ∧
    pglVerifyCentralInvRoute = true ∧
    pglVerifyAllExchangeX = true ∧
    pglVerifyAllExchangeU = true ∧
    verifySparseGramAndRows 6 pglGroupLit pglOrbits pglGramCyc pglGramStats.1 pglGramStats.2.1 pglGramStats.2.2 pglGramMonWits false pglRows = true :=
  ⟨pgl_cir_gram_ok.1, pgl_cir_gram_ok.2.1, pgl_ex_x_ok, pgl_ex_u_ok, pgl_cir_gram_ok.2.2⟩

def pglVerifyAllBases : Bool :=
  let (td0, d0, tr0) := computeSignedTarget pglOrbits pglClassIdOfG (pglCharTable.toList.getD 0 #[]) pglGroupOrbitWits pglBasis0_slope.1 pglBasis0_slope.2 false
  let b0 := verifyPositiveIdentity 6 19 pglRows pglBasis0_rows pglBasis0_weights pglBasis0_den td0 d0 tr0
  let (td1, d1, tr1) := computeSignedTarget pglOrbits pglClassIdOfG (pglCharTable.toList.getD 1 #[]) pglGroupOrbitWits pglBasis1_slope.1 pglBasis1_slope.2 false
  let b1 := verifyPositiveIdentity 6 19 pglRows pglBasis1_rows pglBasis1_weights pglBasis1_den td1 d1 tr1
  let (td2, d2, tr2) := computeAbsoluteTarget pglOrbits pglClassIdOfG pglBasis2_profile pglGroupOrbitWits pglBasis2_slope.1 pglBasis2_slope.2 pglBasis2_budgetOrbs
  let b2 := verifyPositiveAbsIdentity 6 19 pglBasis2_budgetOrbs pglRows pglBasis2_rows pglBasis2_weights pglBasis2_den td2 d2 tr2
  let (td3, d3, tr3) := computeAbsoluteTarget pglOrbits pglClassIdOfG pglBasis3_profile pglGroupOrbitWits pglBasis3_slope.1 pglBasis3_slope.2 pglBasis3_budgetOrbs
  let b3 := verifyPositiveAbsIdentity 6 19 pglBasis3_budgetOrbs pglRows pglBasis3_rows pglBasis3_weights pglBasis3_den td3 d3 tr3
  let (td4, d4, tr4) := computeAbsoluteTarget pglOrbits pglClassIdOfG pglBasis4_profile pglGroupOrbitWits pglBasis4_slope.1 pglBasis4_slope.2 pglBasis4_budgetOrbs
  let b4 := verifyPositiveAbsIdentity 6 19 pglBasis4_budgetOrbs pglRows pglBasis4_rows pglBasis4_weights pglBasis4_den td4 d4 tr4
  b0 && b1 && b2 && b3 && b4

theorem pgl_all_7_irreps_ok : pglVerifyAllBases = true := by
  decide +kernel

theorem psl_group_ok :
    buildPSL25 = pslGroupLit ∧
    verifyGroupLaw 6 60 1 pslGroupLit pslGenIdxs false = true ∧
    verifyDoubleTransitive 6 pslGroupLit = true := by
  decide +kernel

theorem psl_chars_and_orbits_ok :
    verifyClassesAndCharTable 6 pslGroupLit pslGenIdxs pslClassReps pslClassIdOfG 1 1 false pslCharTable = true ∧
    verifyOrbitTotals 6 23 1 pslShapes pslOrbits = true ∧
    verifyOrbitRange 6 pslGroupLit pslShapes pslOrbits 0 23 = true ∧
    verifyGroupOrbitWitnesses 6 pslGroupLit pslOrbits pslGroupOrbitWits = true ∧
    pslS6WitnessTable.size = 720 ∧
    verifyOrbitWitnessTable 6 pslGroupLit pslOrbits pslS6WitnessTable = true := by
  decide +kernel

def pslVerifyCentralInvRoute : Bool :=
  let rTree := BTree.ofList 9 pslRows.toList
  let cOk := pslCentralSpecs.all fun (ri, word, sn, sd) =>
    verifyCentralRow 6 pslShapes pslOrbits word sn sd (BTree.getD (1, none, []) 9 ri rTree).2.2
  let iOk := pslInvSpecs.all fun (ri, o) =>
    verifyInvolutionRow 6 pslOrbits o (BTree.getD (1, none, []) 9 ri rTree).2.2
  let rOk := verifyRouteList 6 pslGroupLit pslOrbits pslRows pslRouteSpecs
  let exMetaOk := pslExchangeSpecs.all fun (ri, isOrd, b, c, k, e, f, aw, bw, div) =>
    verifyExchangeSpecValid 6 isOrd b c k e f aw bw false div (BTree.getD (1, none, []) 9 ri rTree).2.2
  let covOk := pslCentralSpecs.length + pslInvSpecs.length + pslRouteSpecs.length + pslExchangeSpecs.length == pslRows.size
  cOk && iOk && rOk && exMetaOk && covOk

def pslS6BST : BST (Nat × Bool) := buildWitnessBST pslS6WitnessTable
def pslOrbitsTree : BTree OrbitRec := BTree.ofList 8 pslOrbits.toList
def pslRowsTree : BTree (Nat × Option Nat × List (Nat × Int)) := BTree.ofList 9 pslRows.toList

def pslVerifyAllExchangeX : Bool :=
  (  let sp := (pslExchangeSpecs.filter fun t => ([35, 36] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pslRowsTree).2.2)
  verifyExchangeBatchX 6 23 23 6 pslOrbitsTree pslS6BST false [0] [1, 2, 3, 4, 5] 1 sp) &&
  (  let sp := (pslExchangeSpecs.filter fun t => ([37] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pslRowsTree).2.2)
  verifyExchangeBatchX 6 23 23 6 pslOrbitsTree pslS6BST false [0, 1] [2, 3] 2 sp) &&
  (  let sp := (pslExchangeSpecs.filter fun t => ([38, 39] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pslRowsTree).2.2)
  verifyExchangeBatchX 6 23 23 6 pslOrbitsTree pslS6BST false [0, 1] [2, 3, 4] 2 sp) &&
  (  let sp := (pslExchangeSpecs.filter fun t => ([40] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pslRowsTree).2.2)
  verifyExchangeBatchX 6 23 23 6 pslOrbitsTree pslS6BST false [0, 1] [2, 3, 4, 5] 1 sp) &&
  (  let sp := (pslExchangeSpecs.filter fun t => ([41, 42, 43, 44] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pslRowsTree).2.2)
  verifyExchangeBatchX 6 23 23 6 pslOrbitsTree pslS6BST false [0, 1] [2, 3, 4, 5] 2 sp) &&
  (  let sp := (pslExchangeSpecs.filter fun t => ([45] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pslRowsTree).2.2)
  verifyExchangeBatchX 6 23 23 6 pslOrbitsTree pslS6BST false [0, 1] [2, 4] 2 sp) &&
  (  let sp := (pslExchangeSpecs.filter fun t => ([46] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pslRowsTree).2.2)
  verifyExchangeBatchX 6 23 23 6 pslOrbitsTree pslS6BST false [0, 1, 2] [3, 4, 5] 2 sp)
def pslVerifyU0 : Bool :=
  let sp := (pslExchangeSpecs.filter fun t => ([32] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pslRowsTree).2.2)
  verifyExchangeBatchU 6 23 23 6 pslOrbitsTree pslS6BST false [0] [1, 2, 3, 4] 1 sp
def pslVerifyU1 : Bool :=
  let sp := (pslExchangeSpecs.filter fun t => ([33] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pslRowsTree).2.2)
  verifyExchangeBatchU 6 23 23 6 pslOrbitsTree pslS6BST false [0] [1, 2, 3, 4, 5] 1 sp
def pslVerifyU2 : Bool :=
  let sp := (pslExchangeSpecs.filter fun t => ([34] : List Nat).contains t.1).map fun t =>
    (t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pslRowsTree).2.2)
  verifyExchangeBatchU 6 23 23 6 pslOrbitsTree pslS6BST false [0, 1] [2, 3, 5] 2 sp
def pslVerifyAllExchangeU : Bool := pslVerifyU0 && pslVerifyU1 && pslVerifyU2

theorem psl_cir_gram_ok :
    pslRows.size = 47 ∧
    pslVerifyCentralInvRoute = true ∧
    verifySparseGramAndRows 6 pslGroupLit pslOrbits pslGramCyc pslGramStats.1 pslGramStats.2.1 pslGramStats.2.2 pslGramMonWits false pslRows = true := by
  decide +kernel

theorem psl_ex_x_ok : pslVerifyAllExchangeX = true := by decide +kernel
theorem psl_ex_u0_ok : pslVerifyU0 = true := by decide +kernel
theorem psl_ex_u1_ok : pslVerifyU1 = true := by decide +kernel
theorem psl_ex_u2_ok : pslVerifyU2 = true := by decide +kernel
theorem psl_ex_u_ok : pslVerifyAllExchangeU = true := by
  simp [pslVerifyAllExchangeU, psl_ex_u0_ok, psl_ex_u1_ok, psl_ex_u2_ok]

theorem psl_all_47_rows_provenance_ok :
    pslRows.size = 47 ∧
    pslVerifyCentralInvRoute = true ∧
    pslVerifyAllExchangeX = true ∧
    pslVerifyAllExchangeU = true ∧
    verifySparseGramAndRows 6 pslGroupLit pslOrbits pslGramCyc pslGramStats.1 pslGramStats.2.1 pslGramStats.2.2 pslGramMonWits false pslRows = true :=
  ⟨psl_cir_gram_ok.1, psl_cir_gram_ok.2.1, psl_ex_x_ok, psl_ex_u_ok, psl_cir_gram_ok.2.2⟩

def pslVerifyAllBases : Bool :=
  let (td0, d0, tr0) := computeAbsoluteTarget pslOrbits pslClassIdOfG pslBasis0_profile pslGroupOrbitWits pslBasis0_slope.1 pslBasis0_slope.2 pslBasis0_budgetOrbs
  let b0 := verifyPositiveAbsIdentity 6 23 pslBasis0_budgetOrbs pslRows pslBasis0_rows pslBasis0_weights pslBasis0_den td0 d0 tr0
  let (td1, d1, tr1) := computeAbsoluteTarget pslOrbits pslClassIdOfG pslBasis1_profile pslGroupOrbitWits pslBasis1_slope.1 pslBasis1_slope.2 pslBasis1_budgetOrbs
  let b1 := verifyPositiveAbsIdentity 6 23 pslBasis1_budgetOrbs pslRows pslBasis1_rows pslBasis1_weights pslBasis1_den td1 d1 tr1
  let (td2, d2, tr2) := computeAbsoluteTarget pslOrbits pslClassIdOfG pslBasis2_profile pslGroupOrbitWits pslBasis2_slope.1 pslBasis2_slope.2 pslBasis2_budgetOrbs
  let b2 := verifyPositiveAbsIdentity 6 23 pslBasis2_budgetOrbs pslRows pslBasis2_rows pslBasis2_weights pslBasis2_den td2 d2 tr2
  let (td3, d3, tr3) := computeAbsoluteTarget pslOrbits pslClassIdOfG pslBasis3_profile pslGroupOrbitWits pslBasis3_slope.1 pslBasis3_slope.2 pslBasis3_budgetOrbs
  let b3 := verifyPositiveAbsIdentity 6 23 pslBasis3_budgetOrbs pslRows pslBasis3_rows pslBasis3_weights pslBasis3_den td3 d3 tr3
  let (td4, d4, tr4) := computeAbsoluteTarget pslOrbits pslClassIdOfG pslBasis4_profile pslGroupOrbitWits pslBasis4_slope.1 pslBasis4_slope.2 pslBasis4_budgetOrbs
  let b4 := verifyPositiveAbsIdentity 6 23 pslBasis4_budgetOrbs pslRows pslBasis4_rows pslBasis4_weights pslBasis4_den td4 d4 tr4
  b0 && b1 && b2 && b3 && b4

theorem psl_all_5_irreps_and_amd_19_20_ok :
    pslBasis0_slope = (19, 20) ∧ pslVerifyAllBases = true := by
  decide +kernel

def Deg6Statement : Prop :=
  (buildPGL25 = pglGroupLit ∧ verifyGroupLaw 6 120 2 pglGroupLit pglGenIdxs true = true ∧ verifyDoubleTransitive 6 pglGroupLit = true) ∧
  (verifyClassesAndCharTable 6 pglGroupLit pglGenIdxs pglClassReps pglClassIdOfG 0 0 false pglCharTable = true ∧
   verifyOrbitTotals 6 19 0 pglShapes pglOrbits = true ∧
   verifyOrbitRange 6 pglGroupLit pglShapes pglOrbits 0 19 = true ∧
   verifyGroupOrbitWitnesses 6 pglGroupLit pglOrbits pglGroupOrbitWits = true ∧
   pglS6WitnessTable.size = 720 ∧
   verifyOrbitWitnessTable 6 pglGroupLit pglOrbits pglS6WitnessTable = true) ∧
  (pglRows.size = 57 ∧ pglVerifyCentralInvRoute = true ∧ pglVerifyAllExchangeX = true ∧ pglVerifyAllExchangeU = true ∧
   verifySparseGramAndRows 6 pglGroupLit pglOrbits pglGramCyc pglGramStats.1 pglGramStats.2.1 pglGramStats.2.2 pglGramMonWits false pglRows = true) ∧
  (pglVerifyAllBases = true) ∧
  (buildPSL25 = pslGroupLit ∧ verifyGroupLaw 6 60 1 pslGroupLit pslGenIdxs false = true ∧ verifyDoubleTransitive 6 pslGroupLit = true) ∧
  (verifyClassesAndCharTable 6 pslGroupLit pslGenIdxs pslClassReps pslClassIdOfG 1 1 false pslCharTable = true ∧
   verifyOrbitTotals 6 23 1 pslShapes pslOrbits = true ∧
   verifyOrbitRange 6 pslGroupLit pslShapes pslOrbits 0 23 = true ∧
   verifyGroupOrbitWitnesses 6 pslGroupLit pslOrbits pslGroupOrbitWits = true ∧
   pslS6WitnessTable.size = 720 ∧
   verifyOrbitWitnessTable 6 pslGroupLit pslOrbits pslS6WitnessTable = true) ∧
  (pslRows.size = 47 ∧ pslVerifyCentralInvRoute = true ∧ pslVerifyAllExchangeX = true ∧ pslVerifyAllExchangeU = true ∧
   verifySparseGramAndRows 6 pslGroupLit pslOrbits pslGramCyc pslGramStats.1 pslGramStats.2.1 pslGramStats.2.2 pslGramMonWits false pslRows = true) ∧
  (pslBasis0_slope = (19, 20) ∧ pslVerifyAllBases = true)

theorem deg6_verified : Deg6Statement :=
  ⟨pgl_group_ok, pgl_chars_and_orbits_ok, pgl_all_57_rows_provenance_ok, pgl_all_7_irreps_ok,
   psl_group_ok, psl_chars_and_orbits_ok, psl_all_47_rows_provenance_ok, psl_all_5_irreps_and_amd_19_20_ok⟩

end LiebP2.Deg6
