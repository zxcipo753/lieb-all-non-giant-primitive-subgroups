module
public import LiebP2.CensusT3Data

@[expose] public section
namespace LiebP2.CensusT3

open AlgebraCore

/-! First-principles verification of:
    1. Exact squared-rational interval certificates for all 73 `beta[l]` lower bounds (`l in [2, 127]`);
    2. Exact `T_exact <= 1` for all 36 `mid36` groups (`18 <= n <= 32`);
    3. Complete certification of all 2,845 non-giant primitive groups in `33 <= n <= 531` (`ge33`);
    4. Exact disjoint reconciliation of all 188 non-giant primitive groups in `1 <= n <= 32` (`95 + 3 + 36 + 54`). -/

def hNat (aN aD : Nat) : Nat × Nat :=
  let aD2 := aD * aD
  let aN2 := aN * aN
  if 3 * aN ≤ aD then (aD2 + 2 * aN * aD - aN2, aD2)
  else (2 * aD2 + 8 * aN2 - 4 * aN * aD, aD2)

def phiNat (l aN aD : Nat) : Nat × Nat :=
  let (hN, hD) := hNat aN aD
  let (eH, e1) :=
    if l % 3 == 0 then (l / 3, 0)
    else if l % 3 == 2 then (l / 3, 1)
    else (l / 3 - 1, 2)
  (natPow hN eH * natPow (aD + aN) e1, natPow hD eH * natPow aD e1)

def betaTree : BTree (Int × Nat) := BTree.ofList 7 betaTable.toList

def betaVal (l : Nat) : Q := mkQ (BTree.getD (0, 1) 7 l betaTree)

/-- Exact pure-`Nat` cross-multiplied squared-rational interval verification for `beta[l]`
    (ZERO `Rat`, ZERO `Nat.gcd`, native GMP `Nat`!). -/
def verifyBetaCertEntry (entry : Nat × (Int × Nat) × List (Int × Nat)) : Bool :=
  let (l, (valN, valD), ptsP) := entry
  if l < 5 || valD == 0 || valN ≤ (valD : Int) || ptsP.length < 2 then false
  else if BTree.getD (0, 1) 7 l betaTree != (valN, valD) then false
  else
    let bN : Nat := (valN - (valD : Int)).toNat
    let bD : Nat := valD
    let bN2 := bN * bN
    let bD2 := bD * bD
    let leftOk := match ptsP.head? with
      | some (t0Ni, t0D) =>
        t0Ni > 0 && t0D > 0 &&
        (let t0N := t0Ni.toNat; bN2 * natPow t0N (l - 2) ≤ bD2 * natPow t0D (l - 2))
      | none => false
    let endOk := match ptsP.getLast? with
      | some (tLNi, tLD) => tLD > 0 && tLNi == (tLD : Int)
      | none => false
    let rec segs : List (Int × Nat) → Bool
      | [] => true
      | [_] => true
      | (aNi, aD) :: (cNi, cD) :: rest =>
        if aNi ≤ 0 || aD == 0 || cNi ≤ 0 || cD == 0 then false
        else
          let aN := aNi.toNat
          let cN := cNi.toNat
          let (pN, pD) := phiNat l aN aD
          let pmN := pN - pD
          aN * cD < cN * aD && pN > pD &&
          bN2 * natPow cN l * pD * pD ≤ pmN * pmN * bD2 * natPow cD l &&
          segs ((cNi, cD) :: rest)
    leftOk && endOk && segs ptsP

theorem beta_certs_ok :
    betaVal 2 = 2 ∧ betaVal 3 = 5 ∧ betaVal 4 = q 679 100 ∧
    betaCerts.size = 70 ∧
    betaCerts.toList.all verifyBetaCertEntry = true := by
  decide +kernel

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Sound upward-rounded fixed-point check (`S = 2^80`) that `T_exact(hist) <= 1` (ZERO multi-term `Nat.gcd`!). -/
def evalTExactLeOne (hist : List (List Nat × Nat)) : Bool :=
  let sc : Nat := 1 <<< 80
  let (ok, tot) := hist.foldl (fun (st : Bool × Nat) (cycs, cnt) =>
    let (ok0, acc) := st
    if !ok0 || cycs.isEmpty then (ok0, acc)
    else
      let p := cycs.foldl (fun pr l => pr * betaVal l) (1 : Q)
      let d := p - 1
      if d.num ≤ 0 then (false, acc)
      else (true, acc + ceilDiv (cnt * d.den * sc) d.num.toNat)) (true, 0)
  ok && tot ≤ sc

def histOrder (hist : List (List Nat × Nat)) : Nat :=
  hist.foldl (fun s (_, c) => s + c) 0

def verifyHistEntry (entry : Nat × Nat × Nat × List (List Nat × Nat)) : Bool :=
  let (_, _, ord, hist) := entry
  histOrder hist == ord && evalTExactLeOne hist

theorem mid36_all_36_ok :
    mid36Data.size = 36 ∧
    mid36Data.toList.all verifyHistEntry = true := by
  decide +kernel

def verifyAmbientGridAndMat : Bool :=
  let gOk := gridAmbientData.size == 5 && gridAmbientData.toList.all fun (m, hist) =>
    histOrder hist == (factorial m * factorial m) * 2 && evalTExactLeOne hist
  let mOk := matAmbientData.size == 6 && matAmbientData.toList.all fun (ord, hist) =>
    histOrder hist == ord && evalTExactLeOne hist
  gOk && mOk

theorem ambient_grid_and_mat_ok : verifyAmbientGridAndMat = true := by
  decide +kernel

def fastGcdAux : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _, a, 0 => a
  | f + 1, a, b => fastGcdAux f b (a % b)

def verifyMomentTest (n o rk tr mot fl : Nat) : Bool :=
  let scale : Nat := 1 <<< 64
  let (tot, _) := (List.range (n - mot + 1)).foldl (fun (st : Nat × Nat) f =>
    let (acc, prev) := st
    let exp := Nat.max fl (ceilDiv (n - f) 3)
    let den := (1 <<< exp) - 1
    let c0 := o - 1
    let c1 := if f > 0 then Nat.min c0 ((o - n) / f) else c0
    let c2 := if rk > 0 && f ≥ 2 then Nat.min c1 ((o * (rk - 1) - n * (n - 1)) / (f * (f - 1))) else c1
    let c3 := if tr ≥ 3 && f ≥ 3 then
      let (_, _, capF) := (List.range' 3 (Nat.min tr f - 2)).foldl (fun (st2 : Nat × Nat × Nat) j =>
        let (fall, nf, cap) := st2
        let fall' := fall * (f - j + 1)
        let nf' := nf * (n - j + 1)
        (fall', nf', Nat.min cap ((o - nf') / fall'))) (f * (f - 1), n * (n - 1), c2)
      capF
    else c2
    let addTerm :=
      if prev == 0 then ceilDiv (c3 * scale) den
      else if prev != den then ceilDiv (c3 * (prev - den) * scale) (prev * den)
      else 0
    (acc + addTerm, den)) (0, 0)
  tot ≤ scale

def verifyOrderMomEntry (e : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (n, _, o, mu, fl, rk, tr, kind) := e
  if kind == 0 then o ≤ (1 <<< Nat.max fl (ceilDiv mu 3))
  else verifyMomentTest n o rk tr mu fl

def derCounts (m : Nat) : List Nat :=
  let rec go : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc.reverse
    | f + 1, t, acc =>
      let d1 := acc.getD 0 0
      let d2 := acc.getD 1 0
      go f (t + 1) (((t - 1) * (d1 + d2)) :: acc)
  let ds := if m == 0 then [1] else if m == 1 then [1, 0] else go (m - 1) 2 [0, 1]
  (ds.zip (List.range (m + 1))).map fun (dv, t) => choose m t * dv

def camRawCheck (m k r : Nat) : Bool :=
  let d := choose m k
  let n := natPow d r
  let mot := 2 * choose (m - 2) (k - 1) * natPow d (r - 1)
  let sz := natPow (factorial m) r * factorial r
  if sz ≤ (1 <<< ((mot + 2) / 3)) then true
  else if r == 1 && k == 2 then
    let ct := derCounts m
    let sc := 1 <<< 80
    let tot := ((ct.zip (List.range (m + 1))).drop 2).foldl (fun acc (c, t) =>
      if c == 0 then acc
      else
        let motion := n - choose (m - t) 2 - t / 2
        acc + ceilDiv (c * sc) ((1 <<< ((motion + 2) / 3)) - 1)) 0
    tot ≤ sc
  else if k == 1 && r == 2 then
    let ct := derCounts m
    let ctIdx := ct.zip (List.range (m + 1))
    let sc := 1 <<< 80
    let t1 := ctIdx.foldl (fun acc (ca, a) =>
      ctIdx.foldl (fun acc2 (cb, b) =>
        if a == 0 && b == 0 then acc2
        else
          let c := ca * cb
          if c == 0 then acc2
          else
            let motion := n - (m - a) * (m - b)
            acc2 + ceilDiv (c * sc) ((1 <<< ((motion + 2) / 3)) - 1)) acc) 0
    let t2 := ceilDiv (factorial m * factorial m * sc) ((1 <<< ((n - d + 2) / 3)) - 1)
    t1 + t2 ≤ sc
  else false

def rawBudgetLeOne (hist : List (List Nat × Nat)) : Bool :=
  let sc : Nat := 1 <<< 80
  let tot := hist.foldl (fun acc (cycs, cnt) =>
    if cycs.isEmpty then acc
    else
      let den := cycs.foldl (fun p l => p * (1 <<< (l / 2))) 1 - 1
      acc + ceilDiv (cnt * sc) den) 0
  tot ≤ sc

def addOddGroup (oj : List (Nat × Nat)) (v : Nat) : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat))
  | [] => [(v, oj)]
  | (v0, oj0) :: rest => if oj == oj0 then (v0 + v, oj0) :: rest else (v0, oj0) :: addOddGroup oj v rest

def gridUpperCheck (m : Nat) : Bool :=
  if camRawCheck m 1 2 then true
  else
    let grouped := (partitions m).foldl (fun acc p =>
      let v := classSize p
      let oddParts := (p.eraseDups.filter (· % 2 == 1)).map fun s => (s, p.countP (· == s))
      addOddGroup oddParts v acc) []
    let cs := grouped.map fun (v, oj) => (v, oj, oj.foldl (fun s (_, a) => s + a) 0)
    let n := m * m
    let sc := 1 <<< 80
    let fm := factorial m
    let rec pairLoop (v : Nat) (oj : List (Nat × Nat)) : List (Nat × List (Nat × Nat) × Nat) → Nat → Nat
      | [], acc => acc
      | (w, ok, _) :: rest, acc =>
        let od := oj.foldl (fun s1 (s, a) =>
          ok.foldl (fun s2 (t, b) => s2 + a * b * fastGcdAux 8 s t) s1) 0
        let acc' := if od < n then acc + ceilDiv (v * w * 2 * sc) ((1 <<< ((n - od) / 2)) - 1) else acc
        pairLoop v oj rest acc'
    let rec outerLoop : List (Nat × List (Nat × Nat) × Nat) → Nat → Nat
      | [], acc => acc
      | (v, oj, oddCnt) :: rest, acc =>
        let odSelf := oj.foldl (fun s1 (s, a) =>
          oj.foldl (fun s2 (t, b) => s2 + a * b * fastGcdAux 8 s t) s1) 0
        let acc0 := if odSelf < n then acc + ceilDiv (v * v * sc) ((1 <<< ((n - odSelf) / 2)) - 1) else acc
        let acc1 := pairLoop v oj rest acc0
        let acc2 := acc1 + ceilDiv (v * fm * sc) ((1 <<< ((n - oddCnt) / 2)) - 1)
        outerLoop rest acc2
    outerLoop cs 0 ≤ sc

theorem grid_upper_12_ok : gridUpperCheck 12 = true := by decide +kernel
theorem grid_upper_13_ok : gridUpperCheck 13 = true := by decide +kernel
theorem grid_upper_14_ok : gridUpperCheck 14 = true := by decide +kernel
theorem grid_upper_15_ok : gridUpperCheck 15 = true := by decide +kernel
theorem grid_upper_16_ok : gridUpperCheck 16 = true := by decide +kernel
theorem grid_upper_17_ok : gridUpperCheck 17 = true := by decide +kernel
theorem grid_upper_18_ok : gridUpperCheck 18 = true := by decide +kernel

theorem grid_upper_12_to_18_ok : (List.range' 12 7).all gridUpperCheck = true := by
  simp [List.range', List.all, grid_upper_12_ok, grid_upper_13_ok, grid_upper_14_ok,
        grid_upper_15_ok, grid_upper_16_ok, grid_upper_17_ok, grid_upper_18_ok]

theorem ge33_order_and_moment_ok :
    ge33OrderMom.size = 2630 ∧
    ge33OrderMom.toList.all verifyOrderMomEntry = true := by
  decide +kernel

theorem ge33_subsets_and_products_ok :
    ge33SubsetSc.size = 50 ∧ ge33ProdSc.size = 49 ∧
    (ge33SubsetSc.toList.all fun (_, _, o, m, k, isAlt, kind, hist) =>
      let expOrd := if isAlt then factorial m / 2 else factorial m
      o == expOrd && (if kind == 0 then camRawCheck m k 1 else histOrder hist == o && rawBudgetLeOne hist)) = true ∧
    (ge33ProdSc.toList.all fun (n, _, o, m, r) =>
      natPow m r == n && (natPow (factorial m) r * factorial r) % o == 0 &&
      (camRawCheck m 1 r || (r == 2 && 12 ≤ m && m ≤ 18))) = true := by
  decide +kernel

theorem ge33_remaining_116_ok :
    ge33RemHist.size = 77 ∧ ge33RemSets.size = 6 ∧ ge33RemGrid.size = 26 ∧ ge33RemMat.size = 7 ∧
    ge33RemHist.toList.all verifyHistEntry = true ∧
    ge33RemSets.toList.all verifyHistEntry = true ∧
    (ge33RemGrid.toList.all fun (n, _, o, mg) => mg * mg == n && mg ≥ 7 && mg ≤ 11 && ((factorial mg * factorial mg) * 2) % o == 0) = true ∧
    (ge33RemMat.toList.all fun (_, _, o, mi) => mi < matAmbientData.size && (matAmbientData.toList.getD mi (0, [])).1 % o == 0) = true := by
  decide +kernel

def verifyCensus1to32Reconciliation : Bool :=
  let pList := prim1to32.toList
  let totalOk := pList.length == 188 && pList.all (fun (n, _, _, _) => 5 ≤ n && n ≤ 32)
  let solvKeys := pList.filterMap fun (n, id, _, s) => if s then some (n, id) else none
  let le7Keys := pList.filterMap fun (n, id, _, s) => if !s && n ≤ 7 then some (n, id) else none
  let m36Keys := mid36Data.toList.map fun (n, id, _, _) => (n, id)
  let c54Keys := census54Keys.toList.map fun (n, id, _) => (n, id)
  let allKeys := pList.map fun (n, id, _, _) => (n, id)
  let union := solvKeys ++ le7Keys ++ m36Keys ++ c54Keys
  let countsOk := solvKeys.length == 95 && le7Keys.length == 3 && m36Keys.length == 36 && c54Keys.length == 54
  let le7Exact := le7Keys == [(6, 1), (6, 2), (7, 5)]
  let disjOk := union.eraseDups.length == 188
  let eqOk := allKeys.all (fun k => union.contains k) && union.all (fun k => allKeys.contains k)
  totalOk && countsOk && le7Exact && disjOk && eqOk

theorem census_1_to_32_reconciliation_ok :
    ge33OrderMom.size + ge33SubsetSc.size + ge33ProdSc.size +
    ge33RemHist.size + ge33RemSets.size + ge33RemGrid.size + ge33RemMat.size = 2845 ∧
    verifyCensus1to32Reconciliation = true := by
  decide +kernel

def CensusT3Statement : Prop :=
  (betaVal 2 = 2 ∧ betaVal 3 = 5 ∧ betaVal 4 = q 679 100 ∧
   betaCerts.size = 70 ∧ betaCerts.toList.all verifyBetaCertEntry = true) ∧
  (mid36Data.size = 36 ∧ mid36Data.toList.all verifyHistEntry = true) ∧
  (verifyAmbientGridAndMat = true) ∧
  ((List.range' 12 7).all gridUpperCheck = true) ∧
  (ge33OrderMom.size = 2630 ∧ ge33OrderMom.toList.all verifyOrderMomEntry = true) ∧
  (ge33SubsetSc.size = 50 ∧ ge33ProdSc.size = 49 ∧
   (ge33SubsetSc.toList.all fun (_, _, o, m, k, isAlt, kind, hist) =>
     let expOrd := if isAlt then factorial m / 2 else factorial m
     o == expOrd && (if kind == 0 then camRawCheck m k 1 else histOrder hist == o && rawBudgetLeOne hist)) = true ∧
   (ge33ProdSc.toList.all fun (n, _, o, m, r) =>
     natPow m r == n && (natPow (factorial m) r * factorial r) % o == 0 &&
     (camRawCheck m 1 r || (r == 2 && 12 ≤ m && m ≤ 18))) = true) ∧
  (ge33RemHist.size = 77 ∧ ge33RemSets.size = 6 ∧ ge33RemGrid.size = 26 ∧ ge33RemMat.size = 7 ∧
   ge33RemHist.toList.all verifyHistEntry = true ∧ ge33RemSets.toList.all verifyHistEntry = true ∧
   (ge33RemGrid.toList.all fun (n, _, o, mg) => mg * mg == n && mg ≥ 7 && mg ≤ 11 && ((factorial mg * factorial mg) * 2) % o == 0) = true ∧
   (ge33RemMat.toList.all fun (_, _, o, mi) => mi < matAmbientData.size && (matAmbientData.toList.getD mi (0, [])).1 % o == 0) = true) ∧
  (ge33OrderMom.size + ge33SubsetSc.size + ge33ProdSc.size +
   ge33RemHist.size + ge33RemSets.size + ge33RemGrid.size + ge33RemMat.size = 2845 ∧
   verifyCensus1to32Reconciliation = true)

theorem census_t3_verified : CensusT3Statement :=
  ⟨beta_certs_ok, mid36_all_36_ok, ambient_grid_and_mat_ok, grid_upper_12_to_18_ok, ge33_order_and_moment_ok,
   ge33_subsets_and_products_ok, ge33_remaining_116_ok, census_1_to_32_reconciliation_ok⟩

end LiebP2.CensusT3
