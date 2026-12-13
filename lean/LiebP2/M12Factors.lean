module
public import LiebP2.M12Data

@[expose] public section
namespace LiebP2.M12

open AlgebraCore

/-! First-principles verification of all 181 distinct atomic central factors of `M_12`
    using cached 1-cycle-collapsed bivariate crossing tables (`d = 3..12`, `k <= d/2`). -/

def movedCrossingPoly (maxB : Nat) (sh : List Nat) : List (Nat × Nat × Nat) :=
  (sh.filter (· > 1)).foldl (fun acc c =>
    let cp := (cycleCrossingPoly c).filter fun (m, j, _) => m ≤ maxB && j ≤ maxB
    acc.foldl (fun acc2 (m1, j1, v1) =>
      cp.foldl (fun acc3 (m2, j2, v2) =>
        if m1 + m2 ≤ maxB && j1 + j2 ≤ maxB then addCrossingTerm acc3 (m1 + m2) (j1 + j2) (v1 * v2)
        else acc3) acc2) []) [(0, 0, 1)]

def crossCountFromMoved (b j f1 : Nat) (mp : List (Nat × Nat × Nat)) : Nat :=
  mp.foldl (fun acc (m, jj, v) =>
    if jj == j && m ≤ b && b - m ≤ f1 then acc + v * choose f1 (b - m) else acc) 0

def m12CrossTable (d : Nat) : List (List Nat × Nat × Nat × List (Nat × Nat × Nat)) :=
  let maxB := d / 2
  (partitions d).map fun sh => (sh, classSize sh, sh.countP (· == 1), movedCrossingPoly maxB sh)

def m12CrossT3  := m12CrossTable 3
def m12CrossT4  := m12CrossTable 4
def m12CrossT5  := m12CrossTable 5
def m12CrossT6  := m12CrossTable 6
def m12CrossT7  := m12CrossTable 7
def m12CrossT8  := m12CrossTable 8
def m12CrossT9  := m12CrossTable 9
def m12CrossT10 := m12CrossTable 10
def m12CrossT11 := m12CrossTable 11
def m12CrossT12 := m12CrossTable 12

def m12CrossTFor (d : Nat) : List (List Nat × Nat × Nat × List (Nat × Nat × Nat)) :=
  match d with
  | 3 => m12CrossT3 | 4 => m12CrossT4 | 5 => m12CrossT5 | 6 => m12CrossT6
  | 7 => m12CrossT7 | 8 => m12CrossT8 | 9 => m12CrossT9 | 10 => m12CrossT10
  | 11 => m12CrossT11 | 12 => m12CrossT12 | _ => m12CrossTable d

def m12FactorPairs : List (CentralAtom × List (List Nat × Int × Nat)) :=
  m12FactorAtoms.toList.zip m12FactorPolys.toList

def verifyOneFactor (pair : CentralAtom × List (List Nat × Int × Nat)) : Bool :=
  let (a, expected) := pair
  if !a.valid then false
  else match a with
  | .W d k j =>
    if k > d / 2 then false
    else
      let denom : Int := Int.ofNat (choose d k)
      let got : List (List Nat × Int) := (m12CrossTFor d).filterMap fun (sh, csz, f1, mp) =>
        let num := csz * crossCountFromMoved k j f1 mp
        if num == 0 then none else some (sh, Int.ofNat num)
      got.length == expected.length &&
      expected.all fun (sh, vn, vd) =>
        match got.find? (fun (s, _) => s == sh) with
        | some (_, gv) => gv * Int.ofNat vd == vn * denom
        | none => false
  | .V d k j =>
    if k > d / 2 then false
    else
      let denom : Int := Int.ofNat (choose d k)
      let got : List (List Nat × Int) := (m12CrossTFor d).filterMap fun (sh, csz, f1, mp) =>
        let num := csz * crossCountFromMoved k j f1 mp
        if num == 0 then none
        else
          let sgn : Int := if (j + d - sh.length) % 2 == 0 then 1 else -1
          some (sh, sgn * Int.ofNat num)
      got.length == expected.length &&
      expected.all fun (sh, vn, vd) =>
        match got.find? (fun (s, _) => s == sh) with
        | some (_, gv) => gv * Int.ofNat vd == vn * denom
        | none => false
  | _ =>
    let got := evalCentralAtom a
    got.length == expected.length &&
    expected.all fun (sh, vn, vd) =>
      match got.find? (fun (s, _) => s == sh) with
      | some (_, gv) => decide (gv == q vn vd)
      | none => false

def verifyFactorSlice (startIdx count : Nat) : Bool :=
  ((m12FactorPairs.drop startIdx).take count).all verifyOneFactor

theorem verifyFactorSlice_split (a b c : Nat)
    (h1 : verifyFactorSlice a b = true) (h2 : verifyFactorSlice (a + b) c = true) :
    verifyFactorSlice a (b + c) = true := by
  unfold verifyFactorSlice at h1 h2 ⊢
  rw [List.take_add, List.all_append, List.drop_drop, h1, h2]
  rfl

theorem m12_factors_s0_ok : verifyFactorSlice 0 61 = true := by decide +kernel
theorem m12_factors_s1a_ok : verifyFactorSlice 61 20 = true := by decide +kernel
theorem m12_factors_s1b_ok : verifyFactorSlice 81 20 = true := by decide +kernel
theorem m12_factors_s1c_ok : verifyFactorSlice 101 20 = true := by decide +kernel
theorem m12_factors_s1_ok : verifyFactorSlice 61 60 = true :=
  verifyFactorSlice_split 61 40 20
    (verifyFactorSlice_split 61 20 20 m12_factors_s1a_ok m12_factors_s1b_ok)
    m12_factors_s1c_ok
theorem m12_factors_s2a_ok : verifyFactorSlice 121 20 = true := by decide +kernel
theorem m12_factors_s2b_ok : verifyFactorSlice 141 20 = true := by decide +kernel
theorem m12_factors_s2c_ok : verifyFactorSlice 161 20 = true := by decide +kernel
theorem m12_factors_s2_ok : verifyFactorSlice 121 60 = true :=
  verifyFactorSlice_split 121 40 20
    (verifyFactorSlice_split 121 20 20 m12_factors_s2a_ok m12_factors_s2b_ok)
    m12_factors_s2c_ok

end LiebP2.M12
