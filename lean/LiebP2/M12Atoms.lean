module
public import LiebP2.M12Factors

@[expose] public section
namespace LiebP2.M12

open AlgebraCore

/-! Exact Taylor logarithm (`PREC = 2^75`), analytic end ranges (`E ≤ 1/4` and `E ≥ 49`),
    induced representation & coset spectrum, combinatorial invariants, and first-principles
    verification of all 181 central factors and all 469 central `S_12` atom rows. -/

/-! ### Exact outward-rounded fixed-point Taylor `unit_log` (`PREC = 2^75`, zero `Nat.gcd`!) -/

def m12Prec : Nat := 1 <<< 75
def m12P100 : Int := ((1 <<< 100 : Nat) : Int)
def m12M64  : Int := ((1 <<< 64 : Nat) : Int)

@[inline] def fpFloor (num den : Int) : Int := Int.ediv num den
@[inline] def fpCeil  (num den : Int) : Int := Int.ediv (num + den - 1) den

def m12Down (x : Q) : Q :=
  q (Int.ediv (x.num * (m12Prec : Int)) (x.den : Int)) m12Prec

def m12Up (x : Q) : Q :=
  -(m12Down (-x))

def natBitLen (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | f + 1, v, acc => if v == 0 then acc else go f (v >>> 1) (acc + 1)
  go 256 n 0

def natIsqrt (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let init := 1 <<< ((natBitLen n + 1) / 2)
    let rec go : Nat → Nat → Nat
      | 0, a => a
      | f + 1, a =>
        let b := (a + n / a) / 2
        if b ≥ a then a else go f b
    go 256 init

def m12SqrtUp (x : Q) : Q :=
  let target := (x.num.toNat * m12Prec * m12Prec) / x.den
  let m := natIsqrt target
  let m' := if m * m * x.den < x.num.toNat * m12Prec * m12Prec then m + 1 else m
  q (m' : Int) m12Prec

/-- Outward-rounded fixed-point Taylor series for `ln(t)` (`t in [1, 2]`), returned in units of `2^{-75}`
    using pure GMP `Int` arithmetic (ZERO `Nat.gcd`!). -/
def m12UnitLogFP (t : Q) : Int × Int :=
  let p : Int := t.num - (t.den : Int)
  let qI : Int := t.num + (t.den : Int)
  let p2 : Int := p * p
  let q2 : Int := qI * qI
  let lo0 := fpFloor (m12P100 * p) qI
  let hi0 := fpCeil  (m12P100 * p) qI
  let (_, hi33, accLo, accHi) := (List.range 33).foldl (fun (st : Int × Int × Int × Int) (j : Nat) =>
    let (lo, hi, aLo, aHi) := st
    let d : Int := ((2 * j + 1 : Nat) : Int)
    let aLo' := aLo + fpFloor (2 * lo) d
    let aHi' := aHi + fpCeil  (2 * hi) d
    (fpFloor (lo * p2) q2, fpCeil (hi * p2) q2, aLo', aHi')) (lo0, hi0, 0, 0)
  let tailHi := fpCeil (2 * hi33 * q2) (67 * (q2 - p2))
  let shift25 : Int := ((1 <<< 25 : Nat) : Int)
  (fpFloor accLo shift25, fpCeil (accHi + tailHi) shift25)

def m12Log2FP : Int × Int := m12UnitLogFP 2

def m12LogsFP (t : Q) : Int × Int :=
  if t < 1 then
    let invT := (1 : Q) / t
    let kb : Int := (natBitLen invT.num.toNat : Int) - (natBitLen invT.den : Int)
    let k0 : Nat := kb.toNat
    let p2 : Q := ((1 <<< k0 : Nat) : Q)
    let (k, y) := if invT < p2 then (k0 - 1, invT / ((1 <<< (k0 - 1) : Nat) : Q)) else (k0, invT / p2)
    let (a, b) := m12UnitLogFP y
    (-(b + (k : Int) * m12Log2FP.2), -(a + (k : Int) * m12Log2FP.1))
  else
    let kb : Int := (natBitLen t.num.toNat : Int) - (natBitLen t.den : Int)
    let k0 : Nat := kb.toNat
    let p2 : Q := ((1 <<< k0 : Nat) : Q)
    let (k, y) := if t < p2 then (k0 - 1, t / ((1 <<< (k0 - 1) : Nat) : Q)) else (k0, t / p2)
    let (a, b) := m12UnitLogFP y
    (a + (k : Int) * m12Log2FP.1, b + (k : Int) * m12Log2FP.2)

def m12Logs (t : Q) : Q × Q :=
  let (a, b) := m12LogsFP t
  (q a m12Prec, q b m12Prec)

def m12C0 : Q :=
  let s1Num : Int := (List.range' 12 12).foldl (fun (acc : Int) (j : Nat) => acc + (m12LogsFP (j : Q)).1) 0
  let s2 : Q := (List.range' 1 11).foldl (fun (acc : Q) (j : Nat) => acc + q 1 j) (0 : Q)
  q (s1Num - 24 * m12Log2FP.2) m12Prec - (12 : Q) * s2

def m12FBounds (d : Q) : Q × Q :=
  let (a, b) := m12Logs (1 + d)
  let c := (1 : Q) + (1 : Q) / d
  (c * a, c * b)

def m12F1Lo : Q := (m12FBounds 1).1

def m12RadialParams (l u : Q) : Q × Q × Q :=
  let a := (1 : Q) + l / (6 : Q)
  let b := (1 : Q) + u / (6 : Q)
  let fa := m12FBounds a
  let fb := m12FBounds b
  let deriv := (1 : Q) / a - (m12Logs (1 + a)).2 / (a * a)
  let beta := m12Up ((fa.2 - m12F1Lo - deriv * (a - 1)) / ((a - 1) * (a - 1)))
  let slope := (fb.1 - fa.1) / (u - l)
  let intercept := m12C0 + (12 : Q) * (fa.1 - l * slope)
  let linear := (12 : Q) * slope + (2 : Q) / ((52 : Q) * ((1 : Q) + m12SqrtUp ((11 : Q) * u / (6 : Q)) / (21 : Q)))
  (intercept, linear, beta)

/-! ### End ranges, induced spectrum, combinatorics, and central atom provenance -/

def m12VerifyEndRanges : Bool :=
  let left : Q := q 1 4
  let minMotOk := m12ClassMovedCycles.all fun (_, ls) => ls.foldl (· + ·) 0 ≥ 8
  let coeff := m12ClassMovedCycles.foldl (fun acc (cnt, ls) =>
    let m := ls.foldl (· + ·) 0
    let c2 := ls.countP (· == 2)
    let term := (cnt : Q) * ((1 <<< c2 : Nat) : Q) * ratPow (left / (m : Q)) (m / 2) / left
    acc + term) (0 : Q)
  let slope := ((m12FBounds 12).1 - m12F1Lo) / (11 : Q)
  let angular := q 1 52 / ((1 : Q) + q 11 21)
  let largeOk := decide (0 < slope) && decide ((m12Logs 95040).2 < m12C0 + (12 : Q) * m12F1Lo + (98 : Q) * (slope + angular))
  minMotOk && decide (coeff < q 1 11) && largeOk

theorem m12_end_ranges_ok : m12VerifyEndRanges = true := by
  decide +kernel

def m12VerifyCombinatoricsAndRep : Bool :=
  let orbSzTree := BTree.ofList 9 m12OrbitSizes.toList
  let chTree := BTree.ofList 9 m12Children.toList
  let cutTree := BTree.ofList 4 m12Cuts.toList
  let shSzTree := BTree.ofList 7 m12ShapeClassSizes.toList
  let shapesOk := m12Shapes.size == 76 &&
    (m12Shapes.toList.zip m12ShapeClassSizes.toList).all fun (sh, sz) => classSize sh == sz
  let orderOk := 1 + m12ClassOrders.toList.foldl (· + ·) 0 == 95040
  let matchOk := (m12MatchingOrbits.toList.zip m12MatchIdx.toList).all fun (orbs, mIdx) =>
    let sumM := orbs.foldl (fun acc j => acc + BTree.getD 0 9 j orbSzTree) 0
    sumM == BTree.getD 0 7 mIdx shSzTree
  let wedgeOk := BTree.getD 0 9 m12WedgeOrb orbSzTree == 660
  -- Induced decomposition (dim 5040) and coset transposition Vandermonde system
  let dims : List Nat := [1, 132, 1925, 462, 1925, 462, 132, 1]
  let roots : List Int := [66, 24, 6, -6, -24, -66]
  let mults : List Int := [1, 132, 2387, 2387, 132, 1]
  let vandOk := (m12CosetTracePowers.zip (List.range 6)).all fun (pVal, j) =>
    let lhs := (roots.zip mults).foldl (fun acc (r, m) => acc + m * (r ^ j)) (0 : Int)
    lhs == 5040 * pVal
  -- Validate all 1,726 label descriptors against verified cuts/children tables
  let labelsOk := m12Labels.size == 1726 && m12Labels.toList.all fun lbl =>
    match lbl with
    | .atom ai => ai < m12AtomRows.size
    | .lo => true
    | .matching k sgn => 1 ≤ k && k ≤ 6 && (sgn == 1 || sgn == -1)
    | .moment j => j ≤ 4
    | .extend h _ den => h < m12NumOrbits && den > 0 && !(BTree.getD [] 9 h chTree).isEmpty
    | .subset h j => h < m12NumOrbits && (BTree.getD [] 9 h chTree).any (fun (jj, _) => jj == j)
    | .split c j h num den => c < m12NumClasses && num > 0 && den > 0 &&
        (BTree.getD [] 4 c cutTree).any (fun (a, b) => (a == j && b == h) || (a == h && b == j))
    | .radial p => p ≥ 1
  shapesOk && orderOk && matchOk && wedgeOk && dims.foldl (· + ·) 0 == 5040 && vandOk && labelsOk

theorem m12_combinatorics_and_rep_ok : m12VerifyCombinatoricsAndRep = true := by
  decide +kernel

def packMovedShape (sh : List Nat) : Nat :=
  sh.foldl (fun a x => (a <<< 4) + x) 0

def insertPairByKey (kv : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [kv]
  | p :: rest => if kv.1 ≤ p.1 then kv :: p :: rest else p :: insertPairByKey kv rest

def m12ShapeBST : BST Nat :=
  let pairs := (m12Shapes.toList.zip (List.range 76)).map fun (sh, si) =>
    (packMovedShape (sh.filter (· > 1)), si)
  let sorted := ((0, 76) :: pairs).foldl (fun acc kv => insertPairByKey kv acc) []
  BST.ofSortedList sorted

def polyAddMoved (p qPoly : List (Nat × List Nat × Int)) : List (Nat × List Nat × Int) :=
  let insertTerm (acc : List (Nat × List Nat × Int)) (kv : Nat × List Nat × Int) : List (Nat × List Nat × Int) :=
    let (k, sh, v) := kv
    if v == 0 then acc
    else
      let rec go : List (Nat × List Nat × Int) → List (Nat × List Nat × Int)
        | [] => [(k, sh, v)]
        | (k', sh', v') :: rest =>
          if k == k' then
            let s := v' + v
            if s == 0 then rest else (k', sh', s) :: rest
          else (k', sh', v') :: go rest
      go acc
  qPoly.foldl insertTerm p

def polyDisjointMoved (p : List (Nat × List Nat × Int)) (qPoly : List (List Nat × Int)) : List (Nat × List Nat × Int) :=
  p.foldl (fun acc (_, s, v) =>
    qPoly.foldl (fun acc2 (t, w) =>
      let m := sortNatDesc (s ++ t)
      polyAddMoved acc2 [(packMovedShape m, m, v * w)]) acc) []

def m12FastGcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _, a, 0 => a
  | f + 1, a, b => m12FastGcd f b (a % b)

def m12FastLcm (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else (a / m12FastGcd 48 a b) * b

def m12FactorAtomTree : BTree CentralAtom := BTree.ofList 8 m12FactorAtoms.toList
def m12FactorIntPolyTree : BTree (List (List Nat × Int)) :=
  let scaled := m12FactorPolys.toList.map fun raw =>
    let dF := raw.foldl (fun d (_, _, vd) => m12FastLcm d vd) 1
    raw.map fun (sh, vn, vd) => (sh.filter (· > 1), vn * Int.ofNat (dF / vd))
  BTree.ofList 8 scaled

def m12AtomPairs : List (List Nat × List (Nat × Int × Nat)) :=
  m12AtomFactorIds.toList.zip m12AtomRows.toList

def m12Fact12DivSz : List (Nat × Int) :=
  (m12ShapeClassSizes.toList.zip (List.range 76)).map fun (csz, si) => (si, Int.ofNat (479001600 / csz))

/-- Pure-`Int` packed moved-shape + `BST`/`IntTree` verification of central `S_12` atom rows (ZERO `Rat`, ZERO `Nat.gcd`!). -/
def verifyOneAtomRow (pair : List Nat × List (Nat × Int × Nat)) : Bool :=
  let (fids, stored) := pair
  let degSum := fids.foldl (fun s fid => s + (BTree.getD (.I 1) 8 fid m12FactorAtomTree).deg) 0
  if degSum != 12 then false
  else
    let poly : List (Nat × List Nat × Int) := fids.foldl (fun acc fid =>
      polyDisjointMoved acc (BTree.getD [] 8 fid m12FactorIntPolyTree)) [(0, [], 1)]
    let trOpt : Option IntTree := poly.foldl (fun stO (k, _, v) =>
      match stO with
      | none => none
      | some tr =>
        match BST.find? k m12ShapeBST with
        | none => none
        | some si => some (IntTree.addAt 7 si v tr)) (some (IntTree.mkZero 7))
    match trOpt with
    | none => false
    | some tr =>
      if IntTree.getAt 7 76 tr != 0 then false
      else
        let rawTerms : List (Nat × Int) := m12Fact12DivSz.filterMap fun (si, mult) =>
          let v := IntTree.getAt 7 si tr
          if v == 0 then none else some (si, -(v * mult))
        let maxAbs : Nat := rawTerms.foldl (fun mx (_, v) =>
          let av := v.natAbs
          if mx < av then av else mx) 0
        if maxAbs == 0 then false
        else
          let maxAbsI : Int := Int.ofNat maxAbs
          rawTerms.length == stored.length &&
          (rawTerms.zip stored).all fun ((i1, num1), (i2, vn, vd)) =>
            i1 == i2 && num1 * Int.ofNat vd == vn * maxAbsI

def verifyAtomRowSlice (startIdx count : Nat) : Bool :=
  ((m12AtomPairs.drop startIdx).take count).all verifyOneAtomRow

theorem verifyAtomRowSlice_split (a b c : Nat)
    (h1 : verifyAtomRowSlice a b = true) (h2 : verifyAtomRowSlice (a + b) c = true) :
    verifyAtomRowSlice a (b + c) = true := by
  unfold verifyAtomRowSlice at h1 h2 ⊢
  rw [List.take_add, List.all_append, List.drop_drop, h1, h2]
  rfl

theorem m12_atoms_s0a_ok : verifyAtomRowSlice 0 48 = true := by decide +kernel
theorem m12_atoms_s0b_ok : verifyAtomRowSlice 48 47 = true := by decide +kernel
theorem m12_atoms_s0_ok : verifyAtomRowSlice 0 95 = true := verifyAtomRowSlice_split 0 48 47 m12_atoms_s0a_ok m12_atoms_s0b_ok
theorem m12_atoms_s1a_ok : verifyAtomRowSlice 95 48 = true := by decide +kernel
theorem m12_atoms_s1b_ok : verifyAtomRowSlice 143 47 = true := by decide +kernel
theorem m12_atoms_s1_ok : verifyAtomRowSlice 95 95 = true := verifyAtomRowSlice_split 95 48 47 m12_atoms_s1a_ok m12_atoms_s1b_ok
theorem m12_atoms_s2a_ok : verifyAtomRowSlice 190 48 = true := by decide +kernel
theorem m12_atoms_s2b_ok : verifyAtomRowSlice 238 47 = true := by decide +kernel
theorem m12_atoms_s2_ok : verifyAtomRowSlice 190 95 = true := verifyAtomRowSlice_split 190 48 47 m12_atoms_s2a_ok m12_atoms_s2b_ok
theorem m12_atoms_s3a_ok : verifyAtomRowSlice 285 48 = true := by decide +kernel
theorem m12_atoms_s3b_ok : verifyAtomRowSlice 333 47 = true := by decide +kernel
theorem m12_atoms_s3_ok : verifyAtomRowSlice 285 95 = true := verifyAtomRowSlice_split 285 48 47 m12_atoms_s3a_ok m12_atoms_s3b_ok
theorem m12_atoms_s4a_ok : verifyAtomRowSlice 380 45 = true := by decide +kernel
theorem m12_atoms_s4b_ok : verifyAtomRowSlice 425 44 = true := by decide +kernel
theorem m12_atoms_s4_ok : verifyAtomRowSlice 380 89 = true := verifyAtomRowSlice_split 380 45 44 m12_atoms_s4a_ok m12_atoms_s4b_ok

/-! ### Exact sound outward-rounded `IntTree` (`M = 2^64`) cell dual-bound evaluator (ZERO `Nat.gcd`!) -/

structure M12Trees where
  labels   : BTree M12Label
  atomRows : BTree (List (Nat × Int × Nat))
  orbSizes : BTree Nat
  orbEdge  : BTree Nat
  children : BTree (List (Nat × Nat))
  clsOrds  : BTree Nat
  shSizes  : BTree Nat
  shMatch  : BTree Bool
  matchOrb : BTree (List Nat)
  matchIdx : BTree Nat
  cells    : BTree ((Int × Nat) × (Int × Nat) × List (Nat × Nat))

def m12BuildTrees : M12Trees :=
  { labels   := BTree.ofList 11 m12Labels.toList
    atomRows := BTree.ofList 9  m12AtomRows.toList
    orbSizes := BTree.ofList 9  m12OrbitSizes.toList
    orbEdge  := BTree.ofList 9  m12OrbitEdgeCnt.toList
    children := BTree.ofList 9  m12Children.toList
    clsOrds  := BTree.ofList 4  m12ClassOrders.toList
    shSizes  := BTree.ofList 7  m12ShapeClassSizes.toList
    shMatch  := BTree.ofList 7  m12ShapeIsMatching.toList
    matchOrb := BTree.ofList 3  m12MatchingOrbits.toList
    matchIdx := BTree.ofList 3  m12MatchIdx.toList
    cells    := BTree.ofList 5  m12Cells.toList }

@[inline] def qToPair (x : Q) : Int × Nat := (x.num, x.den)

def m12EvalRowRaw (ts : M12Trees) (lbl : M12Label) (lP uP : Int × Nat) (l u : Q) (radParams : Q × Q × Q) :
    List (Nat × Int × Nat) × (Int × Nat) :=
  let eIdx := BTree.getD 0 3 0 ts.matchIdx
  let sIdx := BTree.getD 0 3 1 ts.matchIdx
  let wIdx := m12D + m12WedgeOrb
  match lbl with
  | .atom ai => (BTree.getD [] 9 ai ts.atomRows, (0, 1))
  | .lo => ([(eIdx, (-1, 1))], (-lP.1, lP.2))
  | .matching k sgn =>
    let ords := (BTree.getD [] 3 (k - 1) ts.matchOrb).map fun j => (m12D + j, (-sgn, 1))
    ((BTree.getD 0 3 (k - 1) ts.matchIdx, (sgn, 1)) :: ords, (0, 1))
  | .moment j =>
    let mid := (l + u) / (2 : Q)
    if j == 0 then
      let r := q 65 132
      ([(sIdx, (1, 1)), (wIdx, (1, 1)), (eIdx, qToPair (-r * (l + u)))], qToPair (-r * l * u))
    else if j == 1 then
      ([(sIdx, (-1, 1)), (wIdx, (-1, 1)), (eIdx, qToPair (mid - q 1 2))], qToPair (mid * mid / (2 : Q)))
    else if j == 2 then
      ([(sIdx, (-4, 1)), (wIdx, (-2, 1)), (m12TriIdx, (-3, 1)), (eIdx, qToPair ((4 : Q) * mid - 2))], qToPair ((2 : Q) * mid * mid))
    else if j == 3 then
      let r := q 5 3
      ([(sIdx, (4, 1)), (wIdx, (2, 1)), (eIdx, qToPair (-r * (l + u)))], qToPair (-r * l * u))
    else
      let r := q 67 66
      ([(sIdx, (-2, 1)), (m12TriIdx, (-3, 1)), (eIdx, qToPair ((2 : Q) * r * mid - 2))], qToPair (r * mid * mid))
  | .extend h num den =>
    let k := BTree.getD 0 9 h ts.orbEdge
    let chTerms := (BTree.getD [] 9 h ts.children).map fun (j, c) => (m12D + j, ((c : Int), 1))
    let diagN : Int := ((k + 1 : Nat) : Int) * (num : Int) * (uP.2 : Int) - uP.1 * (den : Int)
    let diagD : Nat := den * uP.2
    let rhsN : Int := Int.ofNat (BTree.getD 0 9 h ts.orbSizes) * Int.ofNat (natPow num (k + 1))
    let rhsD : Nat := natPow den (k + 1)
    ((m12D + h, (diagN, diagD)) :: chTerms, (rhsN, rhsD))
  | .subset h j =>
    ([(m12D + j, (Int.ofNat (BTree.getD 0 9 h ts.orbSizes), BTree.getD 1 9 j ts.orbSizes)),
      (m12D + h, (-1, 1))], (0, 1))
  | .split c j h num den =>
    let nc : Int := Int.ofNat (BTree.getD 0 4 c ts.clsOrds)
    let c1 : Int × Nat := (-(nc * (num : Int)), 2 * BTree.getD 1 9 j ts.orbSizes * den)
    let c2 : Int × Nat := (-(nc * (den : Int)), 2 * BTree.getD 1 9 h ts.orbSizes * num)
    ([(m12Offset + c, (1, 1)), (m12D + j, c1), (m12D + h, c2)], (0, 1))
  | .radial p =>
    let (a, b, beta) := radParams
    let r := q 5 3 * beta
    let pQ : Q := (p : Q)
    let eExtra := qToPair ((-1 : Q) + pQ * (b - r * (l + u)))
    let sExtra := qToPair ((-1 : Q) + (4 : Q) * pQ * beta)
    let baseShapes := (List.range m12D).map fun i =>
      if i == eIdx then (i, eExtra)
      else if i == sIdx then (i, sExtra)
      else (i, (-1, 1))
    let rhs := (1 : Q) - pQ * ((1 : Q) + a - (m12Logs pQ).2 + r * l * u)
    ((wIdx, qToPair ((2 : Q) * pQ * beta)) :: baseShapes, qToPair rhs)

def m12CheckCellWithTrees (ts : M12Trees) (idx : Nat) : Bool :=
  let (lP, uP, entries) := BTree.getD ((0, 1), (0, 1), []) 5 idx ts.cells
  let l := mkQ lP
  let u := mkQ uP
  if !(decide (l < u)) || entries.isEmpty then false
  else if !(entries.all fun (j, n) => j < m12Labels.size && n > 0) then false
  else
    let hasRad := entries.any fun (j, _) =>
      match BTree.getD .lo 11 j ts.labels with | .radial _ => true | _ => false
    let radParams : Q × Q × Q := if hasRad then m12RadialParams l u else (0, 0, 0)
    let tr0 := (List.range m12D).foldl (fun t i => IntTree.addAt 9 i (-m12M64) t) (IntTree.mkZero 9)
    let trInit := (List.range m12NumClasses).foldl (fun t c => IntTree.addAt 9 (m12Offset + c) m12M64 t) tr0
    let (boundHi, loFinal, hiFinal) := entries.foldl (fun (st : Int × IntTree × IntTree) (j, n) =>
      let (bHi, loTr, hiTr) := st
      let lbl := BTree.getD .lo 11 j ts.labels
      let (row, (rN, rD)) := m12EvalRowRaw ts lbl lP uP l u radParams
      let nI : Int := (n : Int)
      let bHi' := if rN == 0 then bHi else bHi + fpCeil (nI * rN * m12M64) ((m12Scale * rD : Nat) : Int)
      let (loTr', hiTr') := row.foldl (fun (t2 : IntTree × IntTree) (col, (vN, vD)) =>
        let (lt, ht) := t2
        if vN == 0 then (lt, ht)
        else
          let num : Int := -(nI * vN) * m12M64
          let den : Int := ((m12Scale * vD : Nat) : Int)
          (IntTree.addAt 9 col (fpFloor num den) lt, IntTree.addAt 9 col (fpCeil num den) ht)) (loTr, hiTr)
      (bHi', loTr', hiTr')) (0, trInit, trInit)
    let totalHi := (List.range m12NumVars).foldl (fun (acc : Int) j =>
      let lj := IntTree.getAt 9 j loFinal
      let hj := IntTree.getAt 9 j hiFinal
      if lj == 0 && hj == 0 then acc
      else if j < m12D then
        let sz : Int := Int.ofNat (BTree.getD 0 7 j ts.shSizes)
        let loB : Int := if BTree.getD false 7 j ts.shMatch then 0 else -sz
        let m1 := if lj * loB ≥ lj * sz then lj * loB else lj * sz
        let m2 := if hj * loB ≥ hj * sz then hj * loB else hj * sz
        acc + (if m1 ≥ m2 then m1 else m2)
      else if j < m12Offset then
        let sz : Int := Int.ofNat (BTree.getD 0 9 (j - m12D) ts.orbSizes)
        let m1 := if hj * sz ≥ 0 then hj * sz else 0
        acc + m1
      else
        let sz : Int := Int.ofNat (BTree.getD 0 4 (j - m12Offset) ts.clsOrds)
        let m1 := if hj * sz ≥ 0 then hj * sz else 0
        acc + m1) boundHi
    decide (16 * totalHi < -m12M64) && decide (1000 * totalHi < -98 * m12M64)

def m12Trees : M12Trees := m12BuildTrees

def m12CheckCellRange (startIdx count : Nat) : Bool :=
  (List.range' startIdx count).all (m12CheckCellWithTrees m12Trees)

def m12VerifyContiguousCover : Bool :=
  let cs := m12Cells.toList
  let rec adj : List ((Int × Nat) × (Int × Nat) × List (Nat × Nat)) → Bool
    | [] => true
    | [_] => true
    | (_, u1, _) :: (l2, u2, e2) :: rest => decide (mkQ u1 == mkQ l2) && adj ((l2, u2, e2) :: rest)
  cs.length == 25 &&
  (match cs.head? with | some (l0, _, _) => decide (mkQ l0 == q 1 4) | none => false) &&
  (match cs.getLast? with | some (_, uL, _) => decide (mkQ uL == 49) | none => false) &&
  adj cs

end LiebP2.M12
