module
public import LiebP2.SpectralData

@[expose] public section
namespace LiebP2.AlgebraCore

/-! Universal algebraic identities, spectral interpolation matrix inversions for `d = 2..12`,
exact closed-form central block polynomials (`I, P, D, M, L, F, S, W, V`), and kernel-fast
binary trees (`IntTree`, `NatTree`). -/

/-- Universal algebraic core of the `P_3` two-edge path bound:
    `x(1-y) + y(1-x) - 2ab = (a - b)^2` whenever `a^2 = x(1-y)` and `b^2 = y(1-x)`. -/
def P3PathAlgebra : Prop :=
  ∀ x y a b : Q, a ^ 2 = x * (1 - y) → b ^ 2 = y * (1 - x) →
    x * (1 - y) + y * (1 - x) - 2 * a * b = (a - b) ^ 2

theorem p3_path_algebra_ok : P3PathAlgebra := by
  intro x y a b ha hb
  grind

/-- Universal Eisenstein `Z[omega]` (`omega = (-1 + i*sqrt(3))/2`) Hermitian form identities:
    for `w_1 = a_1 + b_1 * omega` and `w_2 = a_2 + b_2 * omega`,
      `2 * Re(conj(w_1) * w_2) = (2*a_1 - b_1)*a_2 + (2*b_1 - a_1)*b_2`,
      `2 * Im(conj(w_1) * w_2) / sqrt(3) = a_1*b_2 - b_1*a_2`,
    with exact diagonal sum-of-squares `4 * (a^2 - a*b + b^2) = (2*a - b)^2 + 3*b^2`,
    real symmetry, and imaginary skew-symmetry. -/
def eisensteinTwoRe (a1 b1 a2 b2 : Q) : Q :=
  (2 * a1 - b1) * a2 + (2 * b1 - a1) * b2

def eisensteinTwoIm (a1 b1 a2 b2 : Q) : Q :=
  a1 * b2 - b1 * a2

def EisensteinHermitianAlgebra : Prop :=
  (∀ a b : Q, 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2) ∧
  (∀ a b : Q, eisensteinTwoRe a b a b = 2 * (a ^ 2 - a * b + b ^ 2)) ∧
  (∀ a b : Q, eisensteinTwoIm a b a b = 0) ∧
  (∀ a1 b1 a2 b2 : Q, eisensteinTwoRe a1 b1 a2 b2 = eisensteinTwoRe a2 b2 a1 b1) ∧
  (∀ a1 b1 a2 b2 : Q, eisensteinTwoIm a1 b1 a2 b2 = -(eisensteinTwoIm a2 b2 a1 b1)) ∧
  (∀ a1 b1 a2 b2 : Q,
    let u := (a1 - b1) * a2 - (-b1) * b2
    let v := (a1 - b1) * b2 + (-b1) * a2 - (-b1) * b2
    2 * u - v = eisensteinTwoRe a1 b1 a2 b2 ∧ v = eisensteinTwoIm a1 b1 a2 b2)

theorem eisenstein_hermitian_algebra_ok : EisensteinHermitianAlgebra := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; grind
  · intro a b; unfold eisensteinTwoRe; grind
  · intro a b; unfold eisensteinTwoIm; grind
  · intro a1 b1 a2 b2; unfold eisensteinTwoRe; grind
  · intro a1 b1 a2 b2; unfold eisensteinTwoIm; grind
  · intro a1 b1 a2 b2; dsimp only; unfold eisensteinTwoRe eisensteinTwoIm; refine ⟨?_, ?_⟩ <;> grind

/-- Exact squared-radical inequalities used across all-character and `T_3` proofs:
    - `ASL(3,2)`: `sqrt(2) / 3 < 17 / 36` iff `17^2 * 9 > 2 * 36^2`;
    - `PSL_2(5)`: `(1 + sqrt(5)) / 6 < 5 / 9` and `(sqrt(5) - 1) / 6 < 2 / 9` iff `7^2 > 5 * 3^2`;
    - `T_3` `beta_4`: `(9 + sqrt(21)) / 2 > 679 / 100` iff `21 * 2500 > 229^2`;
    - `PGL_2(5) -> PSL_2(5)` principal slope transfer `(7/8 + 7/8)/2 = 7/8`. -/
def RadicalBoundsStatement : Prop :=
  (17 * 17 * 9 > 2 * 36 * 36) ∧
  (7 * 7 > 5 * 3 * 3) ∧
  (21 * 2500 > 229 * 229) ∧
  ((q 7 8 + q 7 8) / 2 = q 7 8)

theorem radical_bounds_ok : RadicalBoundsStatement := by
  unfold RadicalBoundsStatement
  decide +kernel

/-! ### Exact trace-simplex Lagrange spectral matrix inversions `M_d * M_d^{-1} = I_d` (`d = 2..12`) -/

def spectralMatrixEntry (d k j : Nat) : Q :=
  if j ≤ k then q (choose k j) (choose d j) * ratPow (q d k) j else 0

def spectralDegrees (d : Nat) : List Nat :=
  0 :: List.range' 2 (d - 1)

def verifySpectralInverse (d : Nat) : Bool :=
  let degs := spectralDegrees d
  let invM := spectralInvData d
  if invM.length != d then false
  else
    let ks := List.range' 1 d
    let M : List (List Q) := ks.map fun k => degs.map fun j => spectralMatrixEntry d k j
    (List.range d).all fun i =>
      let rowM := M.getD i []
      (List.range d).all fun j =>
        let dot := (List.range d).foldl (fun acc t =>
          acc + (rowM.getD t 0) * ((invM.getD t []).getD j 0)) (0 : Q)
        let target : Q := if i == j then 1 else 0
        decide (dot == target)

def SpectralInversesStatement : Prop :=
  (List.range' 2 11).all verifySpectralInverse = true

theorem spectral_inverses_ok : SpectralInversesStatement := by
  unfold SpectralInversesStatement
  decide +kernel

/-! ### O(log R) strict binary trees for kernel-fast integer/nat accumulation and lookup -/

inductive IntTree where
  | leaf (v : Int)
  | node (l r : IntTree)
  deriving Repr, DecidableEq

def IntTree.mkZero : Nat → IntTree
  | 0 => .leaf 0
  | d + 1 =>
    let sub := IntTree.mkZero d
    .node sub sub

def IntTree.addAt : Nat → Nat → Int → IntTree → IntTree
  | 0, _, delta, .leaf v =>
    match v + delta with
    | .ofNat 0 => .leaf 0
    | .ofNat (k + 1) => .leaf (.ofNat (k + 1))
    | .negSucc 0 => .leaf (.negSucc 0)
    | .negSucc (k + 1) => .leaf (.negSucc (k + 1))
  | d + 1, idx, delta, .node l r =>
    if idx % 2 == 0 then
      match IntTree.addAt d (idx / 2) delta l with
      | .leaf v => .node (.leaf v) r
      | .node a b => .node (.node a b) r
    else
      match IntTree.addAt d (idx / 2) delta r with
      | .leaf v => .node l (.leaf v)
      | .node a b => .node l (.node a b)
  | _, _, _, t => t

def IntTree.getAt : Nat → Nat → IntTree → Int
  | 0, _, .leaf v => v
  | d + 1, idx, .node l r =>
    if idx % 2 == 0 then IntTree.getAt d (idx / 2) l
    else IntTree.getAt d (idx / 2) r
  | _, _, _ => 0

def IntTree.nonZeroEntries (depth limit : Nat) (t : IntTree) : List (Nat × Int) :=
  let rec go (d bitVal base : Nat) : IntTree → List (Nat × Int) → List (Nat × Int)
    | .leaf v, acc => if base < limit && v != 0 then (base, v) :: acc else acc
    | .node l r, acc =>
      let accR := go (d - 1) (bitVal * 2) (base + bitVal) r acc
      go (d - 1) (bitVal * 2) base l accR
  go depth 1 0 t []

inductive NatTree where
  | leaf (v : Nat)
  | node (l r : NatTree)
  deriving Repr, DecidableEq

def NatTree.ofList (depth : Nat) (xs : List Nat) : NatTree :=
  let rec build (d bitVal base : Nat) (arr : Array Nat) : NatTree :=
    match d with
    | 0 => .leaf (arr.getD base 0)
    | d' + 1 =>
      .node (build d' (bitVal * 2) base arr) (build d' (bitVal * 2) (base + bitVal) arr)
  build depth 1 0 xs.toArray

def NatTree.ofArray (depth : Nat) (arr : Array Nat) : NatTree :=
  let rec build (d bitVal base : Nat) : NatTree :=
    match d with
    | 0 => .leaf (arr.getD base 0)
    | d' + 1 =>
      .node (build d' (bitVal * 2) base) (build d' (bitVal * 2) (base + bitVal))
  build depth 1 0

def NatTree.getAt : Nat → Nat → NatTree → Nat
  | 0, _, .leaf v => v
  | d + 1, idx, .node l r =>
    if idx % 2 == 0 then NatTree.getAt d (idx / 2) l
    else NatTree.getAt d (idx / 2) r
  | _, _, _ => 0

inductive QTree where
  | leaf (v : Q)
  | node (l r : QTree)
  deriving Repr, DecidableEq

def QTree.mkZero : Nat → QTree
  | 0 => .leaf 0
  | d + 1 => let s := QTree.mkZero d; .node s s

def QTree.addAt : Nat → Nat → Q → QTree → QTree
  | 0, _, delta, .leaf v => .leaf (v + delta)
  | d + 1, idx, delta, .node l r =>
    if idx % 2 == 0 then .node (QTree.addAt d (idx / 2) delta l) r
    else .node l (QTree.addAt d (idx / 2) delta r)
  | _, _, _, t => t

def QTree.getAt : Nat → Nat → QTree → Q
  | 0, _, .leaf v => v
  | d + 1, idx, .node l r =>
    if idx % 2 == 0 then QTree.getAt d (idx / 2) l
    else QTree.getAt d (idx / 2) r
  | _, _, _ => 0

/-- Balanced indexable binary tree (order-preserving, O(N) build, O(log N) lookup in kernel). -/
inductive BTree (α : Type) where
  | empty
  | leaf (v : α)
  | node (l r : BTree α)

def BTree.ofListAux {α : Type} : Nat → List α → BTree α × List α
  | 0, [] => (.empty, [])
  | 0, x :: xs => (.leaf x, xs)
  | _ + 1, [] => (.empty, [])
  | d + 1, xs =>
    let (l, rem) := BTree.ofListAux d xs
    let (r, rem2) := BTree.ofListAux d rem
    (.node l r, rem2)

def BTree.ofList {α : Type} (depth : Nat) (xs : List α) : BTree α :=
  (BTree.ofListAux depth xs).1

def BTree.getD {α : Type} (default : α) : Nat → Nat → BTree α → α
  | _, _, .empty => default
  | 0, _, .leaf v => v
  | d + 1, idx, .node l r =>
    let half := 1 <<< d
    if idx < half then BTree.getD default d idx l
    else BTree.getD default d (idx - half) r
  | _, _, _ => default

/-- Balanced binary search tree on `Nat` keys (O(N) build from sorted list, O(log N) lookup in kernel). -/
inductive BST (α : Type) where
  | empty
  | node (key : Nat) (val : α) (l r : BST α)

def BST.ofSortedListAux {α : Type} : Nat → Nat → List (Nat × α) → BST α × List (Nat × α)
  | 0, _, xs => (.empty, xs)
  | _, 0, xs => (.empty, xs)
  | f + 1, n + 1, xs =>
    let leftN := n / 2
    let rightN := n - leftN
    let (l, rem) := BST.ofSortedListAux f leftN xs
    match rem with
    | [] => (l, [])
    | (k, v) :: rem2 =>
      let (r, rem3) := BST.ofSortedListAux f rightN rem2
      (.node k v l r, rem3)

def BST.ofSortedList {α : Type} (xs : List (Nat × α)) : BST α :=
  (BST.ofSortedListAux 18 xs.length xs).1

def BST.find? {α : Type} (key : Nat) : BST α → Option α
  | .empty => none
  | .node k v l r =>
    if key == k then some v
    else if key < k then BST.find? key l
    else BST.find? key r

/-! ### Partitions, symmetric-group class sizes, and exact central block atoms (`I, P, D, M, L, F, S, W, V`) -/

def insertSortedNatDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertSortedNatDesc x ys

def sortNatDesc (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSortedNatDesc x acc) []

def partitionsAux : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _, _ => []
  | fuel + 1, n, limit =>
    let kMax := Nat.min n limit
    (List.range kMax).flatMap fun i =>
      let k := kMax - i
      (partitionsAux fuel (n - k) k).map (k :: ·)

def partitions (n : Nat) : List (List Nat) := partitionsAux n n n

def classSize (shape : List Nat) : Nat :=
  let n := shape.foldl (· + ·) 0
  let uniq := shape.eraseDups
  let denom := uniq.foldl (fun acc k =>
    let m := shape.countP (fun x => x == k)
    acc * (natPow k m) * factorial m) 1
  factorial n / denom

/-- Exact bivariate cycle-crossing polynomial for a single `c`-cycle:
    entries `(m, j, count)` give the number of `m`-subsets of `Z/cZ` with exactly `j` crossing arcs. -/
def cycleCrossingPoly (c : Nat) : List (Nat × Nat × Nat) :=
  if c == 1 then [(0, 0, 1), (1, 0, 1)]
  else
    let proper := (List.range' 1 (c - 1)).flatMap fun m =>
      let jMax := Nat.min m (c - m)
      (List.range' 1 jMax).map fun j =>
        (m, j, (c * choose (m - 1) (j - 1) * choose (c - m - 1) (j - 1)) / j)
    (0, 0, 1) :: (c, 0, 1) :: proper

def addCrossingTerm (acc : List (Nat × Nat × Nat)) (m j v : Nat) : List (Nat × Nat × Nat) :=
  if v == 0 then acc
  else
    let rec go : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
      | [] => [(m, j, v)]
      | (m', j', v') :: rest =>
        if m == m' && j == j' then (m', j', v' + v) :: rest
        else (m', j', v') :: go rest
    go acc

/-- Exact count of `b`-subsets of `{0..n-1}` having `j` crossing arcs under a permutation of cycle shape `sh`
    (where `sh` includes fixed points summing to `n`). -/
def crossingCountNum (b j : Nat) (sh : List Nat) : Nat :=
  let poly := sh.foldl (fun acc c =>
    let cp := cycleCrossingPoly c
    acc.foldl (fun acc2 (m1, j1, v1) =>
      cp.foldl (fun acc3 (m2, j2, v2) =>
        if m1 + m2 ≤ b && j1 + j2 ≤ j then addCrossingTerm acc3 (m1 + m2) (j1 + j2) (v1 * v2)
        else acc3) acc2) []) [(0, 0, 1)]
  match poly.find? (fun (m, jj, _) => m == b && jj == j) with
  | some (_, _, v) => v
  | none => 0

def crossingFrac (n b j : Nat) (sh : List Nat) : Q :=
  q (crossingCountNum b j sh) (choose n b)

abbrev ShapePoly := List (List Nat × Q)

def polyAdd (p qPoly : ShapePoly) : ShapePoly :=
  let insertTerm (acc : ShapePoly) (kv : List Nat × Q) : ShapePoly :=
    let (k, v) := kv
    if v == 0 then acc
    else
      let rec go : ShapePoly → ShapePoly
        | [] => [(k, v)]
        | (k', v') :: rest =>
          if k == k' then
            let s := v' + v
            if s == 0 then rest else (k', s) :: rest
          else (k', v') :: go rest
      go acc
  qPoly.foldl insertTerm p

def polyScale (c : Q) (p : ShapePoly) : ShapePoly :=
  if c == 0 then [] else p.map fun (k, v) => (k, c * v)

def polyDiff (p qPoly : ShapePoly) : ShapePoly :=
  polyAdd p (polyScale (-1) qPoly)

def polyDisjoint (p qPoly : ShapePoly) : ShapePoly :=
  p.foldl (fun acc (s, v) =>
    qPoly.foldl (fun acc2 (t, w) =>
      polyAdd acc2 [(sortNatDesc (s ++ t), v * w)]) acc) []

def polyOne (d : Nat) : ShapePoly := [(List.replicate d 1, 1)]

def polyPerm (d : Nat) : ShapePoly :=
  (partitions d).map fun s => (s, (classSize s : Q))

def polyDet (d : Nat) : ShapePoly :=
  (partitions d).map fun s =>
    let sign : Q := if (d - s.length) % 2 == 0 then 1 else -1
    (s, sign * (classSize s : Q))

def polySpectral (d k : Nat) : ShapePoly :=
  if k == 0 || k > d then []
  else
    let degs := spectralDegrees d
    let invM := spectralInvData d
    let colIdx := k - 1
    (degs.zip (List.range degs.length)).foldl (fun acc (j, rIdx) =>
      let coef := (invM.getD rIdx []).getD colIdx 0
      if coef == 0 then acc
      else
        let term := polyDisjoint (polyDet j) (polyOne (d - j))
        polyAdd acc (polyScale coef term)) []

/-- Central nonnegative polynomial atoms on a block of size `d`:
    `I d`, `P d`, `D d`, `M d k`, `L d k`, `F d k`, `S d k`, `W d k j`, `V d k j`. -/
inductive CentralAtom where
  | I (d : Nat)
  | P (d : Nat)
  | D (d : Nat)
  | M (d k : Nat)
  | L (d k : Nat)
  | F (d k : Nat)
  | S (d k : Nat)
  | W (d k j : Nat)
  | V (d k j : Nat)
  deriving Repr, DecidableEq

def CentralAtom.deg : CentralAtom → Nat
  | .I d | .P d | .D d | .M d _ | .L d _ | .F d _ | .S d _ | .W d _ _ | .V d _ _ => d

def CentralAtom.valid : CentralAtom → Bool
  | .I d | .P d | .D d => d ≥ 1
  | .M d k => k ≥ 1 && 2 * k ≤ d
  | .L d k | .F d k => k ≥ 1 && k < d
  | .S d k => d ≥ 2 && k ≥ 1 && k ≤ d
  | .W d k j | .V d k j => k ≥ 1 && k < d && j ≥ 1 && j ≤ Nat.min k (d - k)

def evalCentralAtom : CentralAtom → ShapePoly
  | .I d => polyOne d
  | .P d => polyPerm d
  | .D d => polyDet d
  | .M d k => [(List.replicate k 2 ++ List.replicate (d - 2 * k) 1, 1)]
  | .L d k => polyDiff (polyPerm d) (polyDisjoint (polyPerm k) (polyPerm (d - k)))
  | .F d k => polyDiff (polyDisjoint (polyDet k) (polyDet (d - k))) (polyDet d)
  | .S d k => polySpectral d k
  | .W d k j =>
    (partitions d).foldl (fun acc sh =>
      let v := (classSize sh : Q) * crossingFrac d k j sh
      if v == 0 then acc else (sh, v) :: acc) []
  | .V d k j =>
    (partitions d).foldl (fun acc sh =>
      let sgn : Q := if (j + d - sh.length) % 2 == 0 then 1 else -1
      let v := sgn * (classSize sh : Q) * crossingFrac d k j sh
      if v == 0 then acc else (sh, v) :: acc) []

def evalCentralWord (atoms : List CentralAtom) : ShapePoly :=
  atoms.foldl (fun acc a => polyDisjoint acc (evalCentralAtom a)) [([], 1)]

def CentralWord.valid (n : Nat) (atoms : List CentralAtom) : Bool :=
  !atoms.isEmpty && atoms.all CentralAtom.valid &&
  (atoms.foldl (fun s a => s + a.deg) 0 == n)

/-- Verify `evalCentralWord` vanishes at the identity shape `[1, ..., 1]` (homogeneous nonnegative cut). -/
def polyAtIdentity (n : Nat) (p : ShapePoly) : Q :=
  match p.find? (fun (sh, _) => sh == List.replicate n 1) with
  | some (_, v) => v
  | none => 0

def AlgebraCoreStatement : Prop :=
  P3PathAlgebra ∧
  EisensteinHermitianAlgebra ∧
  RadicalBoundsStatement ∧
  SpectralInversesStatement

theorem algebra_core_verified : AlgebraCoreStatement :=
  ⟨p3_path_algebra_ok, eisenstein_hermitian_algebra_ok, radical_bounds_ok, spectral_inverses_ok⟩

end LiebP2.AlgebraCore
