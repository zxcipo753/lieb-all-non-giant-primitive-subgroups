module
public import LiebP2.SmallDegData

@[expose] public section
namespace LiebP2.SmallDeg

open AlgebraCore

/-! First-principles verification of `PGL_2(11)` (+ `PSL_2(11)`), `PSL_2(8)` 27-cut certificate,
    `PGL_2(7)` (+ `PSL_2(7)`) central cuts & positivity, `P\Gamma L_2(9)` 41-atom matching basis,
    capacity `p = 14/3` & `p = 16/3` core rational bounds, and the 34-irrep all-character ledger. -/

def upperCRat (r : Nat) : Q :=
  let N : Nat := 10000
  let rec bsearch : Nat → Nat → Nat → Nat
    | 0, _, hi => hi
    | f + 1, lo, hi =>
      if hi ≤ lo + 1 then hi
      else
        let mid := (lo + hi) / 2
        if (r + 1) * natPow (N - mid) r ≥ natPow N r then bsearch f mid hi
        else bsearch f lo mid
  q (bsearch 16 0 N : Int) N

def verifyPGL211 : Bool :=
  let order := (11 * 11 - 1) * (11 * 11 - 11) / 10
  let ordOk := order == 1320 && decide (((order - 1 : Nat) : Q) * ratPow (q 1 8) 4 ≤ 1)
  let bs := pgl211FrameNums.map fun v => q (Int.ofNat v) 1000
  let frameOk := bs.length == 11 &&
    (bs.zip (List.range' 1 11)).all fun (v, j) =>
      decide (0 < v) && decide (v < 1) && decide (((j + 1 : Nat) : Q) * ratPow (1 - v) j ≥ 1)
  let geomProd := (bs.zip (List.range' 1 11)).foldl (fun acc (v, j) => acc * ratPow (4 * v) j) (1 : Q)
  let eOk := decide (geomProd ≥ 1) && decide (q 8 3 + q 5 96 < q 25 9)
  let (ivOk, ended) := (pgl211Intervals.zip (List.range pgl211Intervals.length)).foldl
    (fun (st : Bool × Option Q) ((lP, rOptP, tP), idx) =>
      let (ok, prevOpt) := st
      let l := mkQ lP
      let rOpt := rOptP.map mkQ
      let t := mkQ tP
      if !ok then (false, rOpt)
      else
        let prevMatch := match prevOpt with | some p => decide (p == l) | none => false
        let tOk := decide (0 < t) && decide (t ≤ 1) && decide (0 < l)
        let endsOk : Bool × List Q :=
          match rOpt with
          | none => (idx == pgl211Intervals.length - 1 && decide (t == 1), [l])
          | some r => (decide (l < r), [l, r])
        let z0 := q 9 25 * (if decide (1 ≥ 5 * l / (l + 5)) then (1 : Q) else 5 * l / (l + 5))
        let zOk := decide (z0 ≥ t * t)
        let a := t.num.toNat
        let b := t.den
        let endChecks := endsOk.2.all fun v =>
          let lhs := ratPow ((v * v / 6) * ratPow (z0 / (t * t)) 5) a
          let rhs := ratPow (1 + v) (2 * b)
          decide (lhs ≥ rhs)
        (prevMatch && tOk && endsOk.1 && zOk && endChecks, rOpt)) (true, some (q 1 8))
  let obsOk := pgl211ObstructionParams.all fun (n, b, f) =>
    let k := n * (n - 1) / 2
    let pr := (List.range' 1 (n - 1)).foldl (fun acc r => acc * ratPow (upperCRat r) r) (1 : Q)
    let ub := ratPow (6 : Q) (n * k) * ratPow pr (2 * n) * ratPow (q (Int.ofNat (n - f)) f) (2 * (n - 2 * b) * k)
    decide (ub < 1)
  ordOk && frameOk && eOk && ivOk && ended.isNone && obsOk

theorem pgl211_and_obstructions_ok : verifyPGL211 = true := by
  decide +kernel

def verifyPGammaL29MatchingBasis : Bool :=
  let shapes := (partitions 10).filter fun s => s != List.replicate 10 1
  let nonnegOk := pgammal29MatchBasis.length == 41 && pgammal29MatchBasis.all fun (wOpt, coefP) =>
    let coef := mkQ coefP
    decide (0 ≤ coef) && match wOpt with | none => true | some atoms => CentralWord.valid 10 atoms
  let betaOk := match pgammal29MatchBasis.find? (fun (wOpt, _) => wOpt.isNone) with
    | some (_, bP) => let b := mkQ bP; decide (b ≥ q 17117 100000) && decide (b > q 1 6)
    | none => false
  -- Evaluate exact shape polynomials for all 41 columns and verify exact identity on all 42 partitions of 10
  let polys : List (ShapePoly × Q) := pgammal29MatchBasis.map fun (wOpt, coefP) =>
    let coef := mkQ coefP
    match wOpt with
    | some atoms => (evalCentralWord atoms, coef)
    | none =>
      let tgt : ShapePoly := (List.range' 2 4).map fun r =>
        let sh := List.replicate r 2 ++ List.replicate (10 - 2 * r) 1
        (sh, (classSize sh : Q) * ratPow (q 2 5) (r - 2))
      (tgt, coef)
  let idOk := (polys.foldl (fun acc (p, c) => acc + c * polyAtIdentity 10 p) (0 : Q)) == 0
  let allShapesOk := shapes.all fun sh =>
    let lhs := polys.foldl (fun acc (p, c) =>
      match p.find? (fun (s, _) => s == sh) with
      | some (_, v) => acc + c * v
      | none => acc) (0 : Q)
    let cs : Q := (classSize sh : Q)
    let rhs : Q := if sh == (2 :: List.replicate 8 1) then cs - cs / 3 else cs
    decide (lhs == rhs)
  nonnegOk && betaOk && idOk && allShapesOk

theorem pgammal29_41_atom_matching_basis_ok : verifyPGammaL29MatchingBasis = true := by
  decide +kernel

/-- Sound outward-rounded `IntTree` (`M = 2^64`) verification of the `PSL_2(8)` 27-cut certificate
    (ZERO `Array.getD`, ZERO 200-digit `Nat.gcd`!). -/
def verifyPSL28Certificate : Bool :=
  let m64 : Int := ((1 <<< 64 : Nat) : Int)
  let fl (num den : Int) : Int := Int.ediv num den
  let cl (num den : Int) : Int := Int.ediv (num + den - 1) den
  let (wN, wD) := psl28Weight
  let orbList := psl28OrbitsMeta.toList
  let d := orbList.length
  let covOk := 1 + psl28UpperRows.foldl (fun s (c, _, _) => s + c) 0 == 504
  let lowerValid := psl28LowerCuts.length == 27 && psl28LowerCuts.all fun (atoms, lamP) =>
    CentralWord.valid 9 atoms && decide (0 < mkQ lamP) && decide (polyAtIdentity 9 (evalCentralWord atoms) == 0)
  -- Initialize residual `res[o] = w * sz[o]` as outward-rounded `[lo, hi]` in `IntTree` (depth 10)
  let (resLo0, resHi0) := (orbList.drop 1 |>.zip (List.range' 1 (d - 1))).foldl
    (fun (st : IntTree × IntTree) ((sz, _, _), o) =>
      let num := wN * (sz : Int) * m64
      let den : Int := (wD : Int)
      (IntTree.addAt 10 o (fl num den) st.1, IntTree.addAt 10 o (cl num den) st.2))
    (IntTree.mkZero 10, IntTree.mkZero 10)
  -- Subtract all 8 verified upper forest-routing class sums
  let (resLo1, resHi1) := psl28UpperRows.foldl (fun (st : IntTree × IntTree) (_, _, kvs) =>
    kvs.foldl (fun (t : IntTree × IntTree) (o, vn, vd) =>
      let num := (-vn) * m64
      let den : Int := (vd : Int)
      (IntTree.addAt 10 o (fl num den) t.1, IntTree.addAt 10 o (cl num den) t.2)) st) (resLo0, resHi0)
  -- Accumulate all 27 verified central lower cuts on the 30 partitions of 9 into `IntTree` (depth 5)
  let shWithIdx := psl28Shapes9.toList.zip (List.range psl28Shapes9.size)
  let (shLo, shHi) := psl28LowerCuts.foldl (fun (st : IntTree × IntTree) (atoms, (lamN, lamD)) =>
    let poly := evalCentralWord atoms
    shWithIdx.foldl (fun (t : IntTree × IntTree) (sh, si) =>
      match poly.find? (fun (s, _) => s == sh) with
      | none => t
      | some (_, v) =>
        let num := lamN * v.num * m64
        let den : Int := ((lamD * v.den * classSize sh : Nat) : Int)
        (IntTree.addAt 5 si (fl num den) t.1, IntTree.addAt 5 si (cl num den) t.2)) st)
    (IntTree.mkZero 5, IntTree.mkZero 5)
  -- Sum sound upper bound on `debit` across all 564 non-identity orbits
  let debitHi := (orbList.drop 1 |>.zip (List.range' 1 (d - 1))).foldl (fun (acc : Int) ((sz, si, selfInv), o) =>
    let szI : Int := (sz : Int)
    let rLo := IntTree.getAt 10 o resLo1 - szI * IntTree.getAt 5 si shHi
    let rHi := IntTree.getAt 10 o resHi1 - szI * IntTree.getAt 5 si shLo
    let negLo := if -rLo > 0 then -rLo else 0
    let contrib := if selfInv then negLo else (if rHi > negLo then rHi else negLo)
    acc + contrib) (0 : Int)
  let wHi := cl (wN * m64) (wD : Int)
  covOk && lowerValid && decide (wHi + debitHi < m64)

theorem psl28_27_cut_cert_ok : verifyPSL28Certificate = true := by
  decide +kernel

def verifyPGL27Core : Bool :=
  let aQ := mkQ pgl27Alpha
  pgl27AllMultipliers.length == 59 &&
  pgl27AllMultipliers.all (fun vP => decide (0 < mkQ vP)) &&
  decide (0 < aQ) && decide (aQ < 1) &&
  pgl27CentralCuts.all fun (atoms, lamP) =>
    CentralWord.valid 8 atoms && decide (0 < mkQ lamP) && decide (polyAtIdentity 8 (evalCentralWord atoms) == 0)

theorem pgl27_59_cut_core_ok : verifyPGL27Core = true := by
  decide +kernel

def verifyCapacityCoreBounds : Bool :=
  -- Capacity p = 14/3: 31 frame constants c_r = 1 - u_r with (r+1) u_r^r >= 1, c_r > 1/10, prod c_r^r > (141/1000)^496
  let (f14Ok, prod14) := (cap14UpperRoots.zip (List.range' 1 31)).foldl (fun (st : Bool × Q) (uNum, r) =>
    let (ok, pr) := st
    let u := q (uNum : Int) cap14Den
    let c := 1 - u
    let stepOk := decide (((r + 1 : Nat) : Q) * ratPow u r ≥ 1) && decide (c > q 1 10)
    (ok && stepOk, pr * ratPow c r)) (true, (1 : Q))
  let cap14Ok := cap14UpperRoots.length == 31 && f14Ok &&
    decide (prod14 > ratPow (q 141 1000) 496) &&
    decide (ratPow (q 11 25) 4 < ratPow (q 7 3 * q 141 1000 * (1 + q 11 500)) 3)
  -- Capacity p = 16/3: small-L, AGL(5,2)/PSL(5,2) orders, fixed affine flats in F_2^5
  let lin32 := (List.range 5).foldl (fun acc j => acc * (32 - (1 <<< j))) 1
  let cap16Ok := decide (ratPow (q 41 400) 5 ≤ ratPow (q 1 40) 3) &&
    decide ((62 : Q) * q 41 20 / 40 ≤ q 16 3 * q 20 21) &&
    lin32 == 9999360 && 32 * lin32 == 319979520 &&
    decide (q 32 6 == q 16 3) &&
    32 ≤ natPow 2 6 && natPow 2 6 ≤ natPow 2 16 &&
    natPow 32 6 * natPow 2 31 ≤ factorial 32
  cap14Ok && cap16Ok

theorem capacity_p14_3_and_p16_3_ok : verifyCapacityCoreBounds = true := by
  decide +kernel

def verifyAllCharLedger34 : Bool :=
  let lenOk := allCharLedger34.length == 34
  let slopesOk := allCharLedger34.all fun (_, _, deg, _, sn, sd, bsz) =>
    deg > 0 && sn > 0 && sd > 0 && sn < sd && bsz > 0
  let g0 := allCharLedger34.filter (·.1 == 0)
  let g1 := allCharLedger34.filter (·.1 == 1)
  let g2 := allCharLedger34.filter (·.1 == 2)
  let g3 := allCharLedger34.filter (·.1 == 3)
  let sumSq (xs : List (Nat × Nat × Nat × Bool × Nat × Nat × Nat)) : Nat :=
    xs.foldl (fun s (_, _, d, _, _, _, _) => s + d * d) 0
  lenOk && slopesOk &&
  g0.length == 11 && sumSq g0 == 1344 &&
  g1.length == 11 && sumSq g1 == 1512 &&
  g2.length == 7 && sumSq g2 == 120 &&
  g3.length == 5 && sumSq g3 == 60

theorem all_char_ledger_34_ok : verifyAllCharLedger34 = true := by
  decide +kernel

def SmallDegStatement : Prop :=
  (verifyPGL211 = true) ∧
  (verifyPGammaL29MatchingBasis = true) ∧
  (verifyPSL28Certificate = true) ∧
  (verifyPGL27Core = true) ∧
  (verifyCapacityCoreBounds = true) ∧
  (verifyAllCharLedger34 = true)

theorem small_deg_verified : SmallDegStatement :=
  ⟨pgl211_and_obstructions_ok, pgammal29_41_atom_matching_basis_ok,
   psl28_27_cut_cert_ok, pgl27_59_cut_core_ok, capacity_p14_3_and_p16_3_ok, all_char_ledger_34_ok⟩

end LiebP2.SmallDeg
