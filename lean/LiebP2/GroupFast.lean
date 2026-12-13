module
public import LiebP2.PermGroupCore

@[expose] public section
namespace LiebP2.GroupFast

open AlgebraCore PermGroupCore

/-- Avoid O(N^2) kernel `Array.decEq` by comparing underlying lists head-by-head in O(N). -/
theorem array_eq_of_toList_eq {α : Type} {a b : Array α} (h : a.toList = b.toList) : a = b := by
  cases a; cases b; simp_all

/-! High-speed kernel-cached variants of group-law, character-table, witness-table, routing,
    and sparse Gram verifiers. Accepting prebuilt top-level `BTree`/`BST` definitions ensures
    Lean 4's kernel memoizes them once in `m_whnf` instead of zeta-rebuilding per group element,
    and bitmask/packed-`Nat` accumulators eliminate deep `IntTree` thunk chains. -/

def buildGroupTree (G : Array (Nat × Nat)) : BTree (Nat × Nat) :=
  BTree.ofList 11 G.toList

def buildGroupBST (G : Array (Nat × Nat)) : BST (Nat × Nat) :=
  let gList := G.toList
  BST.ofSortedList ((gList.zip (List.range gList.length)).map fun ((p, lbl), i) => (p, (i, lbl)))

def buildClassBST (G : Array (Nat × Nat)) (classIdOfG : Array Nat) : BST Nat :=
  BST.ofSortedList ((G.toList.zip classIdOfG.toList).map fun ((p, _), c) => (p, c))

def buildOrbitsTree (orbits : Array OrbitRec) : BTree OrbitRec :=
  BTree.ofList 8 orbits.toList

def verifyGroupLawHeader (n expectedOrder modulus : Nat) (G : Array (Nat × Nat))
    (gTree : BTree (Nat × Nat)) (gBST : BST (Nat × Nat))
    (genIdxs : List Nat) (checkParity : Bool) : Bool :=
  let gList := G.toList
  if gList.length != expectedOrder || !isStrictlySortedList gList || genIdxs.isEmpty then false
  else
    match gList with
    | [] => false
    | head :: _ =>
      if head != (idPacked n, 0) then false
      else
        let allValid := gList.all fun (p, lbl) =>
          isValidPerm n p && lbl < modulus &&
          (!checkParity || parityPacked n p == (if lbl == 0 then 1 else -1))
        let gens := genIdxs.map fun gi => BTree.getD (0, 0) 11 gi gTree
        let rec bfs (fuel : Nat) (frontier : List Nat) (vis : Nat) (cnt : Nat) : Nat :=
          match fuel with
          | 0 => cnt
          | f + 1 =>
            if frontier.isEmpty then cnt
            else
              let (nextF, vis', cnt') := frontier.foldl (fun (st : List Nat × Nat × Nat) hIdx =>
                let (nf, vm, c) := st
                let h := (BTree.getD (0, 0) 11 hIdx gTree).1
                gens.foldl (fun (st2 : List Nat × Nat × Nat) (g, _) =>
                  let (nf2, vm2, c2) := st2
                  match BST.find? (compPacked n g h) gBST with
                  | none => (nf2, vm2, c2)
                  | some (idx, _) =>
                    if (vm2 >>> idx) % 2 == 0 then
                      (idx :: nf2, vm2 ||| (1 <<< idx), c2 + 1)
                    else (nf2, vm2, c2)) (nf, vm, c)) ([], vis, cnt)
              bfs f nextF vis' cnt'
        let reached := bfs (expectedOrder + 1) [0] 1 1
        allValid && reached == expectedOrder

def verifyGroupClosedSlice (n modulus : Nat) (G : Array (Nat × Nat))
    (gTree : BTree (Nat × Nat)) (gBST : BST (Nat × Nat))
    (genIdxs : List Nat) (startIdx count : Nat) : Bool :=
  let gens := genIdxs.map fun gi => BTree.getD (0, 0) 11 gi gTree
  ((G.toList.drop startIdx).take count).all fun (h, lh) =>
    let invOk := (BST.find? (invPacked n h) gBST).isSome
    let genOk := gens.all fun (g, lg) =>
      match BST.find? (compPacked n g h) gBST with
      | none => false
      | some (_, lbl2) => lbl2 == (lg + lh) % modulus
    invOk && genOk

def verifyClassInvarAndCounts (n : Nat) (G : Array (Nat × Nat))
    (gTree : BTree (Nat × Nat)) (pToCls : BST Nat)
    (genIdxs : List Nat) (classReps : Array (Nat × Nat)) (classIdOfG : Array Nat) : Bool :=
  let gList := G.toList
  let gSize := gList.length
  let cidList := classIdOfG.toList
  let creps := classReps.toList
  let kCount := creps.length
  if cidList.length != gSize || kCount > 16 then false
  else
    let gens := genIdxs.map fun gi => (BTree.getD (0, 0) 11 gi gTree).1
    let idOk := match creps with | [] => false | (r0, _) :: _ => r0 == idPacked n
    let repsStrict := isStrictlySortedList creps &&
      (creps.zip (List.range kCount)).all fun ((rep, sz), c) =>
        sz > 0 && BST.find? rep pToCls == some c
    let invarOk := (gList.zip cidList).all fun ((p, _), c) =>
      c < kCount && gens.all fun g => BST.find? (conjPacked n p g) pToCls == some c
    let cntPack : Nat := cidList.foldl (fun acc c => acc + (1 <<< (16 * c))) 0
    let countsOk := (creps.zip (List.range kCount)).all fun ((rep, expectedSz), c) =>
      let fiberCnt := (cntPack >>> (16 * c)) % 65536
      let stab := gList.foldl (fun acc (h, _) => if conjPacked n rep h == rep then acc + 1 else acc) 0
      fiberCnt == expectedSz && stab > 0 && gSize % stab == 0 && gSize / stab == expectedSz
    idOk && repsStrict && invarOk && countsOk

def computeStructKOne (n : Nat) (G : Array (Nat × Nat)) (pToCls : BST Nat)
    (classIdOfG : Array Nat) (repK : Nat) : Nat :=
  (G.toList.zip classIdOfG.toList).foldl (fun acc ((g, _), i) =>
    let prodP := compPacked n (invPacked n g) repK
    match BST.find? prodP pToCls with
    | none => acc
    | some j => acc + (1 <<< (16 * (i * 16 + j)))) 0

def verifyCharTableFromStruct (n gSize : Nat) (pToCls : BST Nat)
    (classReps : Array (Nat × Nat)) (structK : List Nat)
    (trace normConst : Int) (isImag : Bool)
    (charTable : Array (Array QuadElem)) : Bool :=
  let creps := classReps.toList
  let kCount := creps.length
  let ctab := charTable.toList.map (·.toList)
  if ctab.length != kCount || structK.length != kCount then false
  else
    let invCls : List Nat := creps.map fun (rep, _) =>
      match BST.find? (invPacked n rep) pToCls with
      | none => kCount
      | some c => c
    let invClsOk := invCls.all (· < kCount)
    let sizes : List Int := creps.map fun (_, sz) => Int.ofNat sz
    let degSqSum : Int := ctab.foldl (fun acc row =>
      let d := (row.getD 0 (0, 0)).1
      acc + d * d) 0
    let rowsOk := (ctab.zip (List.range kCount)).all fun (row, u) =>
      let d0 := row.getD 0 (0, 0)
      let d := d0.1
      if row.length != kCount || d0.2 != 0 || d ≤ 0 then false
      else
        let starOk := (List.range kCount).all fun i =>
          qstar trace isImag (row.getD i (0, 0)) == row.getD (invCls.getD i 0) (0, 0)
        let algOk := (List.range kCount).all fun i =>
          let si := sizes.getD i 0
          let xi := row.getD i (0, 0)
          (List.range kCount).all fun j =>
            let sj := sizes.getD j 0
            let xj := row.getD j (0, 0)
            let lhs := qscale (si * sj) (qmul trace normConst xi xj)
            let rhs := (structK.zip (List.range kCount)).foldl (fun acc (packK, k) =>
              let nijk : Nat := (packK >>> (16 * (i * 16 + j))) % 65536
              if nijk == 0 then acc
              else qadd acc (qscale (d * Int.ofNat nijk * sizes.getD k 0) (row.getD k (0, 0)))) (0, 0)
            lhs == rhs
        let rowOrthOk := (ctab.zip (List.range kCount)).all fun (other, v) =>
          let dot := (List.range kCount).foldl (fun acc i =>
            let prod := qmul trace normConst (row.getD i (0, 0)) (qstar trace isImag (other.getD i (0, 0)))
            qadd acc (qscale (sizes.getD i 0) prod)) (0, 0)
          let expected : QuadElem := if u == v then (Int.ofNat gSize, 0) else (0, 0)
          dot == expected
        starOk && algOk && rowOrthOk
    let colOrthOk := (List.range kCount).all fun i =>
      let si := (creps.getD i (0, 0)).2
      (List.range kCount).all fun j =>
        let dot := ctab.foldl (fun acc row =>
          qadd acc (qmul trace normConst (row.getD i (0, 0)) (qstar trace isImag (row.getD j (0, 0))))) (0, 0)
        let expected : QuadElem := if i == j then (Int.ofNat (gSize / si), 0) else (0, 0)
        dot == expected
    invClsOk && degSqSum == Int.ofNat gSize && rowsOk && colOrthOk

def verifyGroupLawFast (n expectedOrder modulus : Nat) (G : Array (Nat × Nat))
    (gTree : BTree (Nat × Nat)) (gBST : BST (Nat × Nat))
    (genIdxs : List Nat) (checkParity : Bool) : Bool :=
  let gList := G.toList
  if gList.length != expectedOrder || !isStrictlySortedList gList || genIdxs.isEmpty then false
  else
    match gList with
    | [] => false
    | head :: _ =>
      if head != (idPacked n, 0) then false
      else
        let allValid := gList.all fun (p, lbl) =>
          isValidPerm n p && lbl < modulus &&
          (!checkParity || parityPacked n p == (if lbl == 0 then 1 else -1))
        let gens := genIdxs.map fun gi => BTree.getD (0, 0) 11 gi gTree
        let closedOk := gList.all fun (h, lh) =>
          let invOk := (BST.find? (invPacked n h) gBST).isSome
          let genOk := gens.all fun (g, lg) =>
            match BST.find? (compPacked n g h) gBST with
            | none => false
            | some (_, lbl2) => lbl2 == (lg + lh) % modulus
          invOk && genOk
        -- Native GMP Nat bitmask BFS (zero IntTree allocation, O(1) bit checks!)
        let rec bfs (fuel : Nat) (frontier : List Nat) (vis : Nat) (cnt : Nat) : Nat :=
          match fuel with
          | 0 => cnt
          | f + 1 =>
            if frontier.isEmpty then cnt
            else
              let (nextF, vis', cnt') := frontier.foldl (fun (st : List Nat × Nat × Nat) hIdx =>
                let (nf, vm, c) := st
                let h := (BTree.getD (0, 0) 11 hIdx gTree).1
                gens.foldl (fun (st2 : List Nat × Nat × Nat) (g, _) =>
                  let (nf2, vm2, c2) := st2
                  match BST.find? (compPacked n g h) gBST with
                  | none => (nf2, vm2, c2)
                  | some (idx, _) =>
                    if (vm2 >>> idx) % 2 == 0 then
                      (idx :: nf2, vm2 ||| (1 <<< idx), c2 + 1)
                    else (nf2, vm2, c2)) (nf, vm, c)) ([], vis, cnt)
              bfs f nextF vis' cnt'
        let reached := bfs (expectedOrder + 1) [0] 1 1
        allValid && closedOk && reached == expectedOrder

def verifyClassesAndCharTableFast (n : Nat) (G : Array (Nat × Nat))
    (gTree : BTree (Nat × Nat)) (pToCls : BST Nat)
    (genIdxs : List Nat) (classReps : Array (Nat × Nat)) (classIdOfG : Array Nat)
    (trace normConst : Int) (isImag : Bool)
    (charTable : Array (Array QuadElem)) : Bool :=
  let gList := G.toList
  let gSize := gList.length
  let cidList := classIdOfG.toList
  let creps := classReps.toList
  let kCount := creps.length
  let ctab := charTable.toList.map (·.toList)
  if cidList.length != gSize || ctab.length != kCount || kCount > 16 then false
  else
    let gens := genIdxs.map fun gi => (BTree.getD (0, 0) 11 gi gTree).1
    let idOk := match creps with | [] => false | (r0, _) :: _ => r0 == idPacked n
    let repsStrict := isStrictlySortedList creps &&
      (creps.zip (List.range kCount)).all fun ((rep, sz), c) =>
        sz > 0 && BST.find? rep pToCls == some c
    let invarOk := (gList.zip cidList).all fun ((p, _), c) =>
      c < kCount && gens.all fun g => BST.find? (conjPacked n p g) pToCls == some c
    -- Packed 16-bit Nat fiber counter (native GMP Nat.add!)
    let cntPack : Nat := cidList.foldl (fun acc c => acc + (1 <<< (16 * c))) 0
    let countsOk := (creps.zip (List.range kCount)).all fun ((rep, expectedSz), c) =>
      let fiberCnt := (cntPack >>> (16 * c)) % 65536
      let stab := gList.foldl (fun acc (h, _) => if conjPacked n rep h == rep then acc + 1 else acc) 0
      fiberCnt == expectedSz && stab > 0 && gSize % stab == 0 && gSize / stab == expectedSz
    if !(idOk && repsStrict && invarOk && countsOk) then false
    else
      let invCls : List Nat := creps.map fun (rep, _) =>
        match BST.find? (invPacked n rep) pToCls with
        | none => kCount
        | some c => c
      let invClsOk := invCls.all (· < kCount)
      -- Packed 16-bit Nat structure constants N_{ij}^k (16 * 16 = 256 slots <= 4096 bits, pure GMP Nat.add!)
      let structK : List Nat := creps.map fun (repK, _) =>
        (gList.zip cidList).foldl (fun acc ((g, _), i) =>
          let prodP := compPacked n (invPacked n g) repK
          match BST.find? prodP pToCls with
          | none => acc
          | some j => acc + (1 <<< (16 * (i * 16 + j)))) 0
      let sizes : List Int := creps.map fun (_, sz) => Int.ofNat sz
      let degSqSum : Int := ctab.foldl (fun acc row =>
        let d := (row.getD 0 (0, 0)).1
        acc + d * d) 0
      let rowsOk := (ctab.zip (List.range kCount)).all fun (row, u) =>
        let d0 := row.getD 0 (0, 0)
        let d := d0.1
        if row.length != kCount || d0.2 != 0 || d ≤ 0 then false
        else
          let starOk := (List.range kCount).all fun i =>
            qstar trace isImag (row.getD i (0, 0)) == row.getD (invCls.getD i 0) (0, 0)
          let algOk := (List.range kCount).all fun i =>
            let si := sizes.getD i 0
            let xi := row.getD i (0, 0)
            (List.range kCount).all fun j =>
              let sj := sizes.getD j 0
              let xj := row.getD j (0, 0)
              let lhs := qscale (si * sj) (qmul trace normConst xi xj)
              let rhs := (structK.zip (List.range kCount)).foldl (fun acc (packK, k) =>
                let nijk : Nat := (packK >>> (16 * (i * 16 + j))) % 65536
                if nijk == 0 then acc
                else qadd acc (qscale (d * Int.ofNat nijk * sizes.getD k 0) (row.getD k (0, 0)))) (0, 0)
              lhs == rhs
          let rowOrthOk := (ctab.zip (List.range kCount)).all fun (other, v) =>
            let dot := (List.range kCount).foldl (fun acc i =>
              let prod := qmul trace normConst (row.getD i (0, 0)) (qstar trace isImag (other.getD i (0, 0)))
              qadd acc (qscale (sizes.getD i 0) prod)) (0, 0)
            let expected : QuadElem := if u == v then (Int.ofNat gSize, 0) else (0, 0)
            dot == expected
          starOk && algOk && rowOrthOk
      let colOrthOk := (List.range kCount).all fun i =>
        let si := (creps.getD i (0, 0)).2
        (List.range kCount).all fun j =>
          let dot := ctab.foldl (fun acc row =>
            qadd acc (qmul trace normConst (row.getD i (0, 0)) (qstar trace isImag (row.getD j (0, 0))))) (0, 0)
          let expected : QuadElem := if i == j then (Int.ofNat (gSize / si), 0) else (0, 0)
          dot == expected
      invClsOk && degSqSum == Int.ofNat gSize && rowsOk && colOrthOk

def verifyGroupOrbitWitnessesFast (n gSize oSize : Nat) (G : Array (Nat × Nat))
    (gTree : BTree (Nat × Nat)) (oTree : BTree OrbitRec)
    (gOrbitWits : Array (Nat × Bool × Nat)) : Bool :=
  let gList := G.toList
  let wList := gOrbitWits.toList
  if wList.length != gSize || gList.length != gSize then false
  else
    (gList.zip wList).all fun ((g, _), (o, isNeg, hi)) =>
      if o ≥ oSize || hi ≥ gSize then false
      else
        let (rep, _, pairP1, _) := BTree.getD (0, 0, 0, 0) 8 o oTree
        let h := (BTree.getD (0, 0) 11 hi gTree).1
        if !isNeg then conjPacked n rep h == g
        else pairP1 > 0 && conjPacked n (invPacked n rep) h == g

def verifyOrbitWitnessTableFast (n gSize oSize : Nat)
    (gTree : BTree (Nat × Nat)) (oTree : BTree OrbitRec)
    (table : Array (Nat × Nat × Bool × Nat)) : Bool :=
  let tList := table.toList
  isStrictlySortedList (tList.map fun (p, r) => (p, r)) &&
  tList.all fun (p, o, isNeg, gi) =>
    if !isValidPerm n p || o ≥ oSize || gi ≥ gSize then false
    else
      let (rep, _, pairP1, _) := BTree.getD (0, 0, 0, 0) 8 o oTree
      let h := (BTree.getD (0, 0) 11 gi gTree).1
      if !isNeg then conjPacked n rep h == p
      else pairP1 > 0 && conjPacked n (invPacked n rep) h == p

def verifyRouteListFast (n gSize oSize : Nat)
    (gTree : BTree (Nat × Nat)) (oTree : BTree OrbitRec)
    (rTree : BTree (Nat × Option Nat × List (Nat × Int)))
    (specs : List (Nat × Nat × List (List (List Nat)) × List (Nat × Nat × Bool × Nat) × Nat)) : Bool :=
  specs.all fun (ri, o, recs, wits, rDen) =>
    verifyRouteRowWithTrees n gSize oSize gTree oTree o recs wits rDen
      (BTree.getD (1, none, []) 9 ri rTree).2.2

def verifySparseGramAndRowsFast (n gSize : Nat)
    (gTree : BTree (Nat × Nat)) (orbits : Array OrbitRec) (oTree : BTree OrbitRec)
    (cyc : List Nat) (expectedMons expectedDiag expectedPerm : Int)
    (monWits : List (Nat × Nat × Bool × Nat))
    (hermitian : Bool) (rows : Array (Nat × Option Nat × List (Nat × Int))) : Bool :=
  let mat := buildSparseGram n cyc
  let diagOk := (List.range n).all fun i =>
    let e := (mat.getD i []).getD i (0, 0)
    e.2 == 0 && e.1 > 0
  let mons := supportedMonomials n mat
  let permZ := mons.foldl (fun acc (_, z) => qadd acc z) (0, 0)
  let idZ := match mons.find? (fun (p, _) => p == idPacked n) with | some (_, z) => z | none => (0, 0)
  if !diagOk || Int.ofNat mons.length != expectedMons || idZ != (expectedDiag, 0) ||
     permZ != (expectedPerm, 0) || expectedPerm ≤ expectedDiag then false
  else
    let orbList := orbits.toList
    let realCnt := orbList.length
    let witBST := BST.ofSortedList (monWits.map fun (pw, r) => (pw, r))
    let accOpt := mons.foldl (fun stO (p, (x, y)) =>
      match stO with
      | none => none
      | some (rTr, iTr) =>
        match BST.find? p witBST with
        | none => none
        | some (o, isNeg, gi) =>
          if o ≥ realCnt || gi ≥ gSize then none
          else
            let (rep, _, pairP1, _) := BTree.getD (0, 0, 0, 0) 8 o oTree
            let h := (BTree.getD (0, 0) 11 gi gTree).1
            let src := if isNeg then invPacked n rep else rep
            if conjPacked n src h != p then none
            else
              let rTr' := IntTree.addAt 9 o (2 * x - y) rTr
              let iTr' :=
                if hermitian && !isNeg && pairP1 > 0 then
                  IntTree.addAt 9 (pairP1 - 1) (3 * y) iTr
                else iTr
              some (rTr', iTr')) (some (IntTree.mkZero 9, IntTree.mkZero 9))
    match accOpt with
    | none => false
    | some (rTr, iTr) =>
      let coordsTree : QTree :=
        let t1 := (orbList.zip (List.range realCnt)).foldl (fun tr ((_, sz, _, _), o) =>
          QTree.addAt 9 o (q (IntTree.getAt 9 o rTr) (2 * sz)) tr) (QTree.mkZero 9)
        if !hermitian then t1
        else
          orbList.foldl (fun tr (_, sz, pairP1, _) =>
            if pairP1 > 0 then
              QTree.addAt 9 (realCnt + pairP1 - 1) (q (IntTree.getAt 9 (pairP1 - 1) iTr) sz) tr
            else tr) t1
      let dimLim := if hermitian then realCnt + orbList.foldl (fun acc (_, _, p1, _) => if p1 > 0 then acc + 1 else acc) 0 else realCnt
      rows.toList.all fun (_, _, row) =>
        let val := row.foldl (fun acc (c, v) =>
          if c < dimLim then acc + (v : Q) * QTree.getAt 9 c coordsTree else acc) (0 : Q)
        decide (0 ≤ val)

/-- Sparse integer binary tree with O(log N) divide-and-conquer merge (zero deep thunk chains!). -/
inductive FIntTree where
  | zero
  | leaf (v : Int)
  | node (l r : FIntTree)

def FIntTree.addAt : Nat → Nat → Int → FIntTree → FIntTree
  | 0, _, v, .zero => .leaf v
  | 0, _, v, .leaf x => .leaf (x + v)
  | 0, _, _, t => t
  | d + 1, idx, v, .zero =>
    if idx % 2 == 0 then .node (FIntTree.addAt d (idx / 2) v .zero) .zero
    else .node .zero (FIntTree.addAt d (idx / 2) v .zero)
  | d + 1, idx, v, .node l r =>
    if idx % 2 == 0 then .node (FIntTree.addAt d (idx / 2) v l) r
    else .node l (FIntTree.addAt d (idx / 2) v r)
  | _, _, _, t => t

def FIntTree.merge : FIntTree → FIntTree → FIntTree
  | .zero, t => t
  | t, .zero => t
  | .leaf x, .leaf y => .leaf (x + y)
  | .node l1 r1, .node l2 r2 => .node (FIntTree.merge l1 l2) (FIntTree.merge r1 r2)
  | t, _ => t

def FIntTree.getAt : Nat → Nat → FIntTree → Int
  | _, _, .zero => 0
  | 0, _, .leaf x => x
  | d + 1, idx, .node l r =>
    if idx % 2 == 0 then FIntTree.getAt d (idx / 2) l
    else FIntTree.getAt d (idx / 2) r
  | _, _, _ => 0

def buildSparseRowDC (treeDepth : Nat) (wi : Int) (ents : List (Nat × Int)) : FIntTree :=
  let rec go : Nat → List (Nat × Int) → FIntTree
    | _, [] => .zero
    | _, [(c, v)] => if v == 0 then .zero else FIntTree.addAt treeDepth c (wi * v) .zero
    | 0, xs => xs.foldl (fun t (c, v) => if v == 0 then t else FIntTree.addAt treeDepth c (wi * v) t) .zero
    | f + 1, xs =>
      let h := xs.length / 2
      FIntTree.merge (go f (xs.take h)) (go f (xs.drop h))
  go 10 ents

/-- Fast divide-and-conquer positive linear-combination verifier taking prebuilt top-level `rTree`. -/
def verifyPositiveIdentityFast (treeDepth dim rowCnt : Nat)
    (rTree : BTree (Nat × Option Nat × List (Nat × Int)))
    (basisIdxs : List Nat) (weights : List Nat) (commonDen targetDen targetDim : Nat)
    (targetTree : FIntTree) : Bool :=
  if commonDen == 0 || targetDen == 0 || basisIdxs.isEmpty ||
     basisIdxs.length != weights.length || targetDim != dim then false
  else if basisIdxs.eraseDups.length != basisIdxs.length then false
  else
    let pairs := basisIdxs.zip weights
    let validMeta := pairs.all fun (ri, w) =>
      if ri ≥ rowCnt || w == 0 then false
      else
        let (rDen, bOpt, ents) := BTree.getD (0, none, []) 9 ri rTree
        rDen == 1 && bOpt.isNone && ents.all fun (c, v) => c < dim && (c != 0 || v == 0)
    if !validMeta then false
    else
      let rec sumRows : Nat → List (Nat × Nat) → FIntTree
        | _, [] => .zero
        | _, [(ri, w)] =>
          let ents := (BTree.getD (1, none, []) 9 ri rTree).2.2
          buildSparseRowDC treeDepth (Int.ofNat w) ents
        | 0, ps => ps.foldl (fun t (ri, w) =>
            FIntTree.merge t (buildSparseRowDC treeDepth (Int.ofNat w) (BTree.getD (1, none, []) 9 ri rTree).2.2)) .zero
        | f + 1, ps =>
          let h := ps.length / 2
          FIntTree.merge (sumRows f (ps.take h)) (sumRows f (ps.drop h))
      let tr := sumRows 10 pairs
      let tDenI : Int := Int.ofNat targetDen
      let cDenI : Int := Int.ofNat commonDen
      (List.range dim).all fun c =>
        FIntTree.getAt treeDepth c tr * tDenI == cDenI * FIntTree.getAt 9 c targetTree

def verifyPositiveAbsIdentityFast (treeDepth realCnt rowCnt : Nat) (budgetOrbits : Array Nat)
    (rTree : BTree (Nat × Option Nat × List (Nat × Int)))
    (basisIdxs : List Nat) (weights : List Nat) (commonDen targetDen targetDim : Nat)
    (targetTree : FIntTree) : Bool :=
  let bList := budgetOrbits.toList
  let budgetCnt := bList.length
  let dim := realCnt + budgetCnt
  let findBudgetIdx (o : Nat) : Option Nat :=
    (bList.zip (List.range budgetCnt)).find? (fun (bo, _) => bo == o) |>.map (·.2)
  if commonDen == 0 || targetDen == 0 || basisIdxs.isEmpty ||
     basisIdxs.length != weights.length || targetDim != dim then false
  else if basisIdxs.eraseDups.length != basisIdxs.length then false
  else
    let pairs := basisIdxs.zip weights
    let validMeta := pairs.all fun (ri, w) =>
      if ri ≥ rowCnt || w == 0 then false
      else
        let (rDen, bOpt, ents) := BTree.getD (0, none, []) 9 ri rTree
        let bOk := match bOpt with | none => true | some o => (findBudgetIdx o).isSome
        rDen > 0 && bOk && ents.all fun (c, v) => c < realCnt && (c != 0 || v == 0)
    if !validMeta then false
    else
      let evalOne (ri w : Nat) : FIntTree :=
        let wi : Int := Int.ofNat w
        let (rDen, bOpt, ents) := BTree.getD (1, none, []) 9 ri rTree
        let t1 := buildSparseRowDC treeDepth wi ents
        match bOpt with
        | none => t1
        | some o =>
          match findBudgetIdx o with
          | none => t1
          | some bi => FIntTree.addAt treeDepth (realCnt + bi) (wi * Int.ofNat rDen) t1
      let rec sumRows : Nat → List (Nat × Nat) → FIntTree
        | _, [] => .zero
        | _, [(ri, w)] => evalOne ri w
        | 0, ps => ps.foldl (fun t (ri, w) => FIntTree.merge t (evalOne ri w)) .zero
        | f + 1, ps =>
          let h := ps.length / 2
          FIntTree.merge (sumRows f (ps.take h)) (sumRows f (ps.drop h))
      let tr := sumRows 10 pairs
      let tDenI : Int := Int.ofNat targetDen
      let cDenI : Int := Int.ofNat commonDen
      (List.range dim).all fun c =>
        FIntTree.getAt treeDepth c tr * tDenI == cDenI * FIntTree.getAt 9 c targetTree

def computeSignedTargetFast (orbits : Array OrbitRec) (oTree : BTree OrbitRec)
    (classIdOfG : Array Nat) (charRow : Array QuadElem) (gOrbitWits : Array (Nat × Bool × Nat))
    (slopeNum slopeDen : Nat) (hermitian : Bool) : Nat × Nat × FIntTree :=
  let orbList := orbits.toList
  let realCnt := orbList.length
  let pairCnt := orbList.foldl (fun acc (_, _, p1, _) => if p1 > 0 then acc + 1 else acc) 0
  let dim := if hermitian then realCnt + pairCnt else realCnt
  let tDen := 2 * slopeDen
  let sNumI : Int := Int.ofNat slopeNum
  let sDenI : Int := Int.ofNat slopeDen
  let cRowList := charRow.toList
  let rec sumOrbs : Nat → List (OrbitRec × Nat) → FIntTree
    | _, [] => .zero
    | _, [((_, sz, _, _), o)] => if o == 0 then .zero else FIntTree.addAt 9 o (2 * sNumI * Int.ofNat sz) .zero
    | 0, xs => xs.foldl (fun t ((_, sz, _, _), o) => if o == 0 then t else FIntTree.addAt 9 o (2 * sNumI * Int.ofNat sz) t) .zero
    | f + 1, xs =>
      let h := xs.length / 2
      FIntTree.merge (sumOrbs f (xs.take h)) (sumOrbs f (xs.drop h))
  let tr0 := sumOrbs 10 (orbList.zip (List.range realCnt))
  let evalG (o : Nat) (isNeg : Bool) (c : Nat) : FIntTree :=
    if o == 0 then .zero
    else
      let (a, b) := cRowList.getD c (0, 0)
      let tA := FIntTree.addAt 9 o (-(sDenI * (2 * a - b))) .zero
      if hermitian && b != 0 then
        let pairP1 := (BTree.getD (0, 0, 0, 0) 8 o oTree).2.2.1
        let imagIdx := realCnt + (pairP1 - 1)
        let delta := if !isNeg then sDenI * b else -(sDenI * b)
        FIntTree.addAt 9 imagIdx delta tA
      else tA
  let rec sumG : Nat → List ((Nat × Bool × Nat) × Nat) → FIntTree
    | _, [] => .zero
    | _, [((o, isNeg, _), c)] => evalG o isNeg c
    | 0, xs => xs.foldl (fun t ((o, isNeg, _), c) => FIntTree.merge t (evalG o isNeg c)) .zero
    | f + 1, xs =>
      let h := xs.length / 2
      FIntTree.merge (sumG f (xs.take h)) (sumG f (xs.drop h))
  let tr1 := FIntTree.merge tr0 (sumG 12 (gOrbitWits.toList.zip classIdOfG.toList))
  (tDen, dim, tr1)

def computeAbsoluteTargetFast (orbits : Array OrbitRec) (classIdOfG : Array Nat)
    (profile : Array (Int × Nat)) (gOrbitWits : Array (Nat × Bool × Nat))
    (slopeNum slopeDen : Nat) (budgetOrbits : Array Nat) : Nat × Nat × FIntTree :=
  let orbList := orbits.toList
  let realCnt := orbList.length
  let bList := budgetOrbits.toList
  let dim := realCnt + bList.length
  let profList := profile.toList
  let profDen := profList.foldl (fun acc (_, d) => Nat.lcm acc d) 1
  let tDen := Nat.lcm slopeDen profDen
  let scaleSlope : Int := Int.ofNat (tDen / slopeDen) * Int.ofNat slopeNum
  let rec sumOrbs : Nat → List (OrbitRec × Nat) → FIntTree
    | _, [] => .zero
    | _, [((_, sz, _, _), o)] => if o == 0 then .zero else FIntTree.addAt 9 o (scaleSlope * Int.ofNat sz) .zero
    | 0, xs => xs.foldl (fun t ((_, sz, _, _), o) => if o == 0 then t else FIntTree.addAt 9 o (scaleSlope * Int.ofNat sz) t) .zero
    | f + 1, xs =>
      let h := xs.length / 2
      FIntTree.merge (sumOrbs f (xs.take h)) (sumOrbs f (xs.drop h))
  let tr0 := sumOrbs 10 (orbList.zip (List.range realCnt))
  let rec sumMass : Nat → List ((Nat × Bool × Nat) × Nat) → FIntTree
    | _, [] => .zero
    | _, [((o, _, _), c)] =>
      if o == 0 then .zero
      else
        let (wn, wd) := profList.getD c (0, 1)
        if wn == 0 then .zero
        else FIntTree.addAt 9 o (wn * Int.ofNat (tDen / wd)) .zero
    | 0, xs => xs.foldl (fun t ((o, _, _), c) =>
        if o == 0 then t
        else
          let (wn, wd) := profList.getD c (0, 1)
          if wn == 0 then t else FIntTree.addAt 9 o (wn * Int.ofNat (tDen / wd)) t) .zero
    | f + 1, xs =>
      let h := xs.length / 2
      FIntTree.merge (sumMass f (xs.take h)) (sumMass f (xs.drop h))
  let massTree := sumMass 12 (gOrbitWits.toList.zip classIdOfG.toList)
  let tr1 := (bList.zip (List.range bList.length)).foldl (fun tr (o, bi) =>
    FIntTree.addAt 9 (realCnt + bi) (FIntTree.getAt 9 o massTree) tr) tr0
  (tDen, dim, tr1)

end LiebP2.GroupFast
