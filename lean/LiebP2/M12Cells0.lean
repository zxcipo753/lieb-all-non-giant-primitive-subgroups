module
public import LiebP2.M12Atoms

@[expose] public section
namespace LiebP2.M12

open AlgebraCore

/-! Sparse integer binary tree + divide-and-conquer cell accumulation (`O(log N)` merge depth,
    zero `Nat.gcd`, zero deep recursion) for the 25-cell `M_12` cover on `[1/4, 49]`. -/

inductive SIntTree where
  | zero
  | leaf (v : Int)
  | node (l r : SIntTree)

def SIntTree.addAt : Nat → Nat → Int → SIntTree → SIntTree
  | 0, _, v, .zero => .leaf v
  | 0, _, v, .leaf x => .leaf (x + v)
  | 0, _, _, t => t
  | d + 1, idx, v, .zero =>
    if idx % 2 == 0 then .node (SIntTree.addAt d (idx / 2) v .zero) .zero
    else .node .zero (SIntTree.addAt d (idx / 2) v .zero)
  | d + 1, idx, v, .node l r =>
    if idx % 2 == 0 then .node (SIntTree.addAt d (idx / 2) v l) r
    else .node l (SIntTree.addAt d (idx / 2) v r)
  | _, _, _, t => t

def SIntTree.merge : SIntTree → SIntTree → SIntTree
  | .zero, t => t
  | t, .zero => t
  | .leaf x, .leaf y => .leaf (x + y)
  | .node l1 r1, .node l2 r2 => .node (SIntTree.merge l1 l2) (SIntTree.merge r1 r2)
  | t, _ => t

def SIntTree.getAt : Nat → Nat → SIntTree → Int
  | _, _, .zero => 0
  | 0, _, .leaf x => x
  | d + 1, idx, .node l r =>
    if idx % 2 == 0 then SIntTree.getAt d (idx / 2) l
    else SIntTree.getAt d (idx / 2) r
  | _, _, _ => 0

def m12CheckCellDC (idx : Nat) : Bool :=
  let ts := m12Trees
  let (lP, uP, entries) := BTree.getD ((0, 1), (0, 1), []) 5 idx ts.cells
  let l := mkQ lP
  let u := mkQ uP
  if !(decide (l < u)) || entries.isEmpty then false
  else if !(entries.all fun (j, n) => j < m12Labels.size && n > 0) then false
  else
    let hasRad := entries.any fun (j, _) =>
      match BTree.getD .lo 11 j ts.labels with | .radial _ => true | _ => false
    let radParams : Q × Q × Q := if hasRad then m12RadialParams l u else (0, 0, 0)
    let evalOne (j n : Nat) : Int × SIntTree × SIntTree :=
      let lbl := BTree.getD .lo 11 j ts.labels
      let (row, (rN, rD)) := m12EvalRowRaw ts lbl lP uP l u radParams
      let nI : Int := Int.ofNat n
      let bHi := if rN == 0 then 0 else fpCeil (nI * rN * m12M64) (Int.ofNat (m12Scale * rD))
      let (loT, hiT) := row.foldl (fun (t2 : SIntTree × SIntTree) (col, (vN, vD)) =>
        if vN == 0 then t2
        else
          let num : Int := -(nI * vN) * m12M64
          let den : Int := Int.ofNat (m12Scale * vD)
          (SIntTree.addAt 9 col (fpFloor num den) t2.1, SIntTree.addAt 9 col (fpCeil num den) t2.2)) (.zero, .zero)
      (bHi, loT, hiT)
    let rec evalDC : Nat → List (Nat × Nat) → Int × SIntTree × SIntTree
      | _, [] => (0, .zero, .zero)
      | _, [(j, n)] => evalOne j n
      | 0, es => es.foldl (fun (b, lo, hi) (j, n) =>
          let (b1, lo1, hi1) := evalOne j n
          (b + b1, SIntTree.merge lo lo1, SIntTree.merge hi hi1)) (0, .zero, .zero)
      | f + 1, es =>
        let half := es.length / 2
        let (b1, lo1, hi1) := evalDC f (es.take half)
        let (b2, lo2, hi2) := evalDC f (es.drop half)
        (b1 + b2, SIntTree.merge lo1 lo2, SIntTree.merge hi1 hi2)
    let (boundHi, loAcc, hiAcc) := evalDC 12 entries
    let totalHi := (List.range m12NumVars).foldl (fun (acc : Int) j =>
      let initV : Int := if j < m12D then -m12M64 else if j < m12Offset then 0 else m12M64
      let lj := initV + SIntTree.getAt 9 j loAcc
      let hj := initV + SIntTree.getAt 9 j hiAcc
      if lj == 0 && hj == 0 then acc
      else if j < m12D then
        let sz : Int := Int.ofNat (BTree.getD 0 7 j ts.shSizes)
        let loB : Int := if BTree.getD false 7 j ts.shMatch then 0 else -sz
        let m1 := if lj * loB ≥ lj * sz then lj * loB else lj * sz
        let m2 := if hj * loB ≥ hj * sz then hj * loB else hj * sz
        acc + (if m1 ≥ m2 then m1 else m2)
      else if j < m12Offset then
        let sz : Int := Int.ofNat (BTree.getD 0 9 (j - m12D) ts.orbSizes)
        acc + (if hj * sz ≥ 0 then hj * sz else 0)
      else
        let sz : Int := Int.ofNat (BTree.getD 0 4 (j - m12Offset) ts.clsOrds)
        acc + (if hj * sz ≥ 0 then hj * sz else 0)) boundHi
    decide (16 * totalHi < -m12M64) && decide (1000 * totalHi < -98 * m12M64)

def m12CheckCellRangeDC (startIdx count : Nat) : Bool :=
  (List.range' startIdx count).all m12CheckCellDC

theorem m12_cell_0_ok : m12CheckCellDC 0 = true := by decide +kernel
theorem m12_cell_1_ok : m12CheckCellDC 1 = true := by decide +kernel
theorem m12_cell_2_ok : m12CheckCellDC 2 = true := by decide +kernel
theorem m12_cell_3_ok : m12CheckCellDC 3 = true := by decide +kernel
theorem m12_cell_4_ok : m12CheckCellDC 4 = true := by decide +kernel
theorem m12_cells_0_to_4_ok : m12CheckCellRangeDC 0 5 = true := by
  simp [m12CheckCellRangeDC, List.range', List.all, m12_cell_0_ok, m12_cell_1_ok, m12_cell_2_ok, m12_cell_3_ok, m12_cell_4_ok]

end LiebP2.M12
