module
public import LiebP2.ASL32Orbits

@[expose] public section
namespace LiebP2.ASL32

open AlgebraCore PermGroupCore GroupFast

def aslRowsTree : BTree (Nat × Option Nat × List (Nat × Int)) := BTree.ofList 9 aslRows.toList
def aslCompactBST : BST (Nat × Bool) := buildWitnessBST aslCompactWits

def aslVerifyCentralInv : Bool :=
  (aslCentralSpecs.all fun (ri, word, sn, sd) =>
    verifyCentralRow 8 aslShapes aslOrbits word sn sd (BTree.getD (1, none, []) 9 ri aslRowsTree).2.2) &&
  (aslInvSpecs.all fun (ri, o) =>
    verifyInvolutionRow 8 aslOrbits o (BTree.getD (1, none, []) 9 ri aslRowsTree).2.2)

theorem asl_central_and_inv_ok :
    aslRows.size = 311 ∧
    aslCentralSpecs.length = 37 ∧
    aslInvSpecs.length = 2 ∧
    aslVerifyCentralInv = true := by
  decide +kernel

theorem asl_route_25_ok :
    aslRouteSpecs.length = 25 ∧
    verifyRouteListFast 8 1344 64 aslGroupTree aslOrbitsTree aslRowsTree aslRouteSpecs = true := by
  decide +kernel

def aslVerifyExchangeSpecs : Bool :=
  aslExchangeSpecs.all fun (ri, isOrd, b, c, k, e, f, aw, bw, div) =>
    verifyExchangeSpecValid 8 isOrd b c k e f aw bw false div (BTree.getD (1, none, []) 9 ri aslRowsTree).2.2

theorem asl_ex_specs_ok : aslExchangeSpecs.length = 247 ∧ aslVerifyExchangeSpecs = true := by decide +kernel
theorem asl_gram_ok :
    verifySparseGramAndRowsFast 8 1344 aslGroupTree aslOrbits aslOrbitsTree aslGramCyc aslGramStats.1 aslGramStats.2.1 aslGramStats.2.2 aslGramMonWits false aslRows = true := by
  decide +kernel

theorem asl_exchange_specs_and_gram_ok :
    aslExchangeSpecs.length = 247 ∧
    aslVerifyExchangeSpecs = true ∧
    verifySparseGramAndRowsFast 8 1344 aslGroupTree aslOrbits aslOrbitsTree aslGramCyc aslGramStats.1 aslGramStats.2.1 aslGramStats.2.2 aslGramMonWits false aslRows = true :=
  ⟨asl_ex_specs_ok.1, asl_ex_specs_ok.2, asl_gram_ok⟩

def aslCompactX_0 : Bool :=
    (let sp := (aslExchangeSpecs.filter fun t => ([83] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0] [1, 2, 3, 4, 5] 1 sp) &&
    (let sp := (aslExchangeSpecs.filter fun t => ([87, 88, 89, 90] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1] [2, 3, 4, 5] 2 sp) &&
    (let sp := (aslExchangeSpecs.filter fun t => ([119, 120, 121] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1] [2, 3, 4, 6] 1 sp)
def aslCompactX_1 : Bool :=
    (let sp := (aslExchangeSpecs.filter fun t => ([122, 123, 124, 125, 126, 127] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1] [2, 3, 4, 6] 2 sp) &&
    (let sp := (aslExchangeSpecs.filter fun t => ([128, 129] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1] [2, 4, 6] 2 sp) &&
    (let sp := (aslExchangeSpecs.filter fun t => ([130, 131] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1, 2] [3, 4, 5] 1 sp) &&
    (let sp := (aslExchangeSpecs.filter fun t => ([132, 133] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1, 2] [3, 4, 5] 2 sp)
def aslCompactX_2 : Bool :=
    (let sp := (aslExchangeSpecs.filter fun t => ([134, 135] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1, 2] [3, 4, 5] 3 sp) &&
    (let sp := (aslExchangeSpecs.filter fun t => ([151, 152, 153, 154, 155, 156] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1, 2] [3, 4, 5, 6] 3 sp) &&
    (let sp := (aslExchangeSpecs.filter fun t => ([205] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1, 2] [4, 5, 6] 2 sp)
def aslCompactX_3 : Bool :=
    (let sp := (aslExchangeSpecs.filter fun t => ([206] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1, 2] [4, 5, 6] 3 sp) &&
    (let sp := (aslExchangeSpecs.filter fun t => ([213, 214, 215, 216] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1, 2] [4, 5, 6, 7] 3 sp) &&
    (let sp := (aslExchangeSpecs.filter fun t => ([248, 249, 250, 251, 252] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1, 2, 3] [4, 5, 6, 7] 4 sp) &&
    (let sp := (aslExchangeSpecs.filter fun t => ([300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 aslRowsTree).2.2)
   verifyExchangeBatchX 8 64 64 7 aslOrbitsTree aslCompactBST false [0, 1, 2, 4] [3, 5, 6, 7] 4 sp)

def aslVerifyCompactExchange : Bool :=
  verifyOrbitWitnessTableFast 8 1344 64 aslGroupTree aslOrbitsTree aslCompactWits &&
  aslCompactX_0 && aslCompactX_1 && aslCompactX_2 && aslCompactX_3

theorem asl_compact_wits_ok : verifyOrbitWitnessTableFast 8 1344 64 aslGroupTree aslOrbitsTree aslCompactWits = true := by decide +kernel
theorem asl_compact_x_0_ok : aslCompactX_0 = true := by decide +kernel
theorem asl_compact_x_1_ok : aslCompactX_1 = true := by decide +kernel
theorem asl_compact_x_2_ok : aslCompactX_2 = true := by decide +kernel
theorem asl_compact_x_3_ok : aslCompactX_3 = true := by decide +kernel

theorem asl_compact_exchange_ok : aslVerifyCompactExchange = true := by
  simp [aslVerifyCompactExchange, asl_compact_wits_ok, asl_compact_x_0_ok, asl_compact_x_1_ok, asl_compact_x_2_ok, asl_compact_x_3_ok]

end LiebP2.ASL32
