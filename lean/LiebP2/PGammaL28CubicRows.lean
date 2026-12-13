module
public import LiebP2.PGammaL28CubicData
public import LiebP2.PGammaL28OrbitsA
public import LiebP2.PGammaL28OrbitsB
public import LiebP2.PGammaL28OrbitsC

@[expose] public section
namespace LiebP2.PGammaL28

open AlgebraCore PermGroupCore GroupFast

def pgCuRowsTree : BTree (Nat × Option Nat × List (Nat × Int)) := BTree.ofList 9 pgCuRows.toList
def pgCuCompactBST : BST (Nat × Bool) := buildWitnessBST pgCuCompactWits

def pgCuVerifyCentralAndSpecs : Bool :=
  (pgCuCentralSpecs.all fun (ri, word, sn, sd) =>
    verifyCentralRow 9 pgShapes pgOrbits word sn sd (BTree.getD (1, none, []) 9 ri pgCuRowsTree).2.2) &&
  (pgCuExchangeSpecs.all fun (ri, isOrd, b, c, k, e, f, aw, bw, div) =>
    verifyExchangeSpecValid 9 isOrd b c k e f aw bw true div (BTree.getD (1, none, []) 9 ri pgCuRowsTree).2.2)

theorem pg_cubic_central_and_specs_ok :
    pgCuRows.size = 282 ∧
    pgCuCentralSpecs.length = 3 ∧
    pgCuExchangeSpecs.length = 279 ∧
    (pgCuExchangeSpecs.countP fun t => t.2.2.2.2.2.2.2.2.1.any (· != 0)) = 230 ∧
    (pgCuExchangeSpecs.countP fun t => t.2.2.2.2.2.2.2.2.1.all (· == 0)) = 49 ∧
    pgCuVerifyCentralAndSpecs = true := by
  decide +kernel

def pgCuCompactS0 : Bool :=   (let sp := (pgCuExchangeSpecs.filter fun t => ([4, 5, 6] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pgCuRowsTree).2.2)
   verifyExchangeBatchX 9 201 283 9 pgOrbitsTree pgCuCompactBST true [0, 1] [2, 3, 4, 5, 6] 2 sp)
def pgCuCompactS1 : Bool :=   (let sp := (pgCuExchangeSpecs.filter fun t => ([45] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pgCuRowsTree).2.2)
   verifyExchangeBatchX 9 201 283 9 pgOrbitsTree pgCuCompactBST true [0, 1, 2] [3, 4, 5, 6] 2 sp)
def pgCuCompactS2 : Bool :=   (let sp := (pgCuExchangeSpecs.filter fun t => ([46, 47] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pgCuRowsTree).2.2)
   verifyExchangeBatchX 9 201 283 9 pgOrbitsTree pgCuCompactBST true [0, 1, 2] [3, 4, 5, 6] 3 sp)
def pgCuCompactS3 : Bool :=   (let sp := (pgCuExchangeSpecs.filter fun t => ([182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pgCuRowsTree).2.2)
   verifyExchangeBatchX 9 201 283 9 pgOrbitsTree pgCuCompactBST true [0, 1, 2, 3] [4, 5, 6, 7] 4 sp)
def pgCuCompactS4 : Bool :=   (let sp := (pgCuExchangeSpecs.filter fun t => ([275, 276, 277, 278, 279, 280, 281] : List Nat).contains t.1).map fun t =>
     (t.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.1.toNat, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, (BTree.getD (1, none, []) 9 t.1 pgCuRowsTree).2.2)
   verifyExchangeBatchX 9 201 283 9 pgOrbitsTree pgCuCompactBST true [0, 1, 2, 3] [4, 5, 6, 8] 4 sp)

def pgCuVerifyCompactSplits : Bool :=
  verifyOrbitWitnessTableFast 9 1512 201 pgGroupTree pgOrbitsTree pgCuCompactWits &&
  pgCuCompactS0 && pgCuCompactS1 && pgCuCompactS2 && pgCuCompactS3 && pgCuCompactS4

theorem pg_cu_wits_ok : verifyOrbitWitnessTableFast 9 1512 201 pgGroupTree pgOrbitsTree pgCuCompactWits = true := by decide +kernel
theorem pg_cu_s0_ok : pgCuCompactS0 = true := by decide +kernel
theorem pg_cu_s1_ok : pgCuCompactS1 = true := by decide +kernel
theorem pg_cu_s2_ok : pgCuCompactS2 = true := by decide +kernel
theorem pg_cu_s3_ok : pgCuCompactS3 = true := by decide +kernel
theorem pg_cu_s4_ok : pgCuCompactS4 = true := by decide +kernel
theorem pg_cu_gram_ok :
    verifySparseGramAndRowsFast 9 1512 pgGroupTree pgOrbits pgOrbitsTree pgGramCyc pgGramStats.1 pgGramStats.2.1 pgGramStats.2.2 pgGramMonWits true pgCuRows = true := by
  decide +kernel

theorem pg_cubic_compact_splits_and_gram_ok :
    pgCuVerifyCompactSplits = true ∧
    verifySparseGramAndRowsFast 9 1512 pgGroupTree pgOrbits pgOrbitsTree pgGramCyc pgGramStats.1 pgGramStats.2.1 pgGramStats.2.2 pgGramMonWits true pgCuRows = true :=
  ⟨by simp [pgCuVerifyCompactSplits, pg_cu_wits_ok, pg_cu_s0_ok, pg_cu_s1_ok, pg_cu_s2_ok, pg_cu_s3_ok, pg_cu_s4_ok], pg_cu_gram_ok⟩

end LiebP2.PGammaL28
