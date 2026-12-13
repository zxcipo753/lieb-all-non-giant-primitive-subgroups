module
public import LiebP2.AlgebraCore

@[expose] public section
namespace LiebP2.PermGroupCore

open AlgebraCore

/-! Core permutation-group, character-table, Hermitian orbit-partition, routing, exchange SOS,
and positive linear-combination certificate verification engine.
Uses pure structural `List` iteration + `BTree`/`BST`/`IntTree`/`QTree` O(log N) lookups
(ZERO `Array.all`, ZERO `Array.getD` in hot loops, ZERO well-founded recursion). -/

/-! ### Packed permutations (4 bits per entry, MSB = index 0) -/

def packPerm (p : List Nat) : Nat :=
  p.foldl (fun acc x => (acc <<< 4) + x) 0

def unpackPerm (n p : Nat) : List Nat :=
  (List.range n).map fun i => (p >>> (4 * (n - 1 - i))) % 16

@[inline] def getNib (n v i : Nat) : Nat := (v >>> (4 * (n - 1 - i))) % 16
@[inline] def getNib6 (v i : Nat) : Nat := (v >>> (4 * (5 - i))) % 16
@[inline] def getNib8 (v i : Nat) : Nat := (v >>> (4 * (7 - i))) % 16
@[inline] def getNib9 (v i : Nat) : Nat := (v >>> (4 * (8 - i))) % 16

def idPacked (n : Nat) : Nat := packPerm (List.range n)

def isValidPerm (n p : Nat) : Bool :=
  let mask := (List.range n).foldl (fun m i =>
    let v := getNib n p i
    if v < n then m ||| (1 <<< v) else m) 0
  mask == (1 <<< n) - 1

def invPacked6 (p : Nat) : Nat :=
  (0 <<< (4 * (5 - ((p >>> 20) % 16)))) +
  (1 <<< (4 * (5 - ((p >>> 16) % 16)))) +
  (2 <<< (4 * (5 - ((p >>> 12) % 16)))) +
  (3 <<< (4 * (5 - ((p >>> 8) % 16)))) +
  (4 <<< (4 * (5 - ((p >>> 4) % 16)))) +
  (5 <<< (4 * (5 - (p % 16))))

def invPacked8 (p : Nat) : Nat :=
  (0 <<< (4 * (7 - ((p >>> 28) % 16)))) +
  (1 <<< (4 * (7 - ((p >>> 24) % 16)))) +
  (2 <<< (4 * (7 - ((p >>> 20) % 16)))) +
  (3 <<< (4 * (7 - ((p >>> 16) % 16)))) +
  (4 <<< (4 * (7 - ((p >>> 12) % 16)))) +
  (5 <<< (4 * (7 - ((p >>> 8) % 16)))) +
  (6 <<< (4 * (7 - ((p >>> 4) % 16)))) +
  (7 <<< (4 * (7 - (p % 16))))

def invPacked9 (p : Nat) : Nat :=
  (0 <<< (4 * (8 - ((p >>> 32) % 16)))) +
  (1 <<< (4 * (8 - ((p >>> 28) % 16)))) +
  (2 <<< (4 * (8 - ((p >>> 24) % 16)))) +
  (3 <<< (4 * (8 - ((p >>> 20) % 16)))) +
  (4 <<< (4 * (8 - ((p >>> 16) % 16)))) +
  (5 <<< (4 * (8 - ((p >>> 12) % 16)))) +
  (6 <<< (4 * (8 - ((p >>> 8) % 16)))) +
  (7 <<< (4 * (8 - ((p >>> 4) % 16)))) +
  (8 <<< (4 * (8 - (p % 16))))

@[inline] def invPacked (n p : Nat) : Nat :=
  if n == 6 then invPacked6 p
  else if n == 8 then invPacked8 p
  else if n == 9 then invPacked9 p
  else (List.range n).foldl (fun acc i => acc + (i <<< (4 * (n - 1 - getNib n p i)))) 0

def compPacked6 (g h : Nat) : Nat :=
  (getNib6 g ((h >>> 20) % 16) <<< 20) +
  (getNib6 g ((h >>> 16) % 16) <<< 16) +
  (getNib6 g ((h >>> 12) % 16) <<< 12) +
  (getNib6 g ((h >>> 8) % 16) <<< 8) +
  (getNib6 g ((h >>> 4) % 16) <<< 4) +
  (getNib6 g (h % 16))

def compPacked8 (g h : Nat) : Nat :=
  (getNib8 g ((h >>> 28) % 16) <<< 28) +
  (getNib8 g ((h >>> 24) % 16) <<< 24) +
  (getNib8 g ((h >>> 20) % 16) <<< 20) +
  (getNib8 g ((h >>> 16) % 16) <<< 16) +
  (getNib8 g ((h >>> 12) % 16) <<< 12) +
  (getNib8 g ((h >>> 8) % 16) <<< 8) +
  (getNib8 g ((h >>> 4) % 16) <<< 4) +
  (getNib8 g (h % 16))

def compPacked9 (g h : Nat) : Nat :=
  (getNib9 g ((h >>> 32) % 16) <<< 32) +
  (getNib9 g ((h >>> 28) % 16) <<< 28) +
  (getNib9 g ((h >>> 24) % 16) <<< 24) +
  (getNib9 g ((h >>> 20) % 16) <<< 20) +
  (getNib9 g ((h >>> 16) % 16) <<< 16) +
  (getNib9 g ((h >>> 12) % 16) <<< 12) +
  (getNib9 g ((h >>> 8) % 16) <<< 8) +
  (getNib9 g ((h >>> 4) % 16) <<< 4) +
  (getNib9 g (h % 16))

@[inline] def compPacked (n g h : Nat) : Nat :=
  if n == 6 then compPacked6 g h
  else if n == 8 then compPacked8 g h
  else if n == 9 then compPacked9 g h
  else (List.range n).foldl (fun acc i => (acc <<< 4) + getNib n g (getNib n h i)) 0

def conjPacked6 (p h : Nat) : Nat :=
  let h0 := (h >>> 20) % 16
  let h1 := (h >>> 16) % 16
  let h2 := (h >>> 12) % 16
  let h3 := (h >>> 8) % 16
  let h4 := (h >>> 4) % 16
  let h5 := h % 16
  (getNib6 h ((p >>> 20) % 16) <<< (4 * (5 - h0))) +
  (getNib6 h ((p >>> 16) % 16) <<< (4 * (5 - h1))) +
  (getNib6 h ((p >>> 12) % 16) <<< (4 * (5 - h2))) +
  (getNib6 h ((p >>> 8) % 16) <<< (4 * (5 - h3))) +
  (getNib6 h ((p >>> 4) % 16) <<< (4 * (5 - h4))) +
  (getNib6 h (p % 16) <<< (4 * (5 - h5)))

def conjPacked8 (p h : Nat) : Nat :=
  let h0 := (h >>> 28) % 16
  let h1 := (h >>> 24) % 16
  let h2 := (h >>> 20) % 16
  let h3 := (h >>> 16) % 16
  let h4 := (h >>> 12) % 16
  let h5 := (h >>> 8) % 16
  let h6 := (h >>> 4) % 16
  let h7 := h % 16
  (getNib8 h ((p >>> 28) % 16) <<< (4 * (7 - h0))) +
  (getNib8 h ((p >>> 24) % 16) <<< (4 * (7 - h1))) +
  (getNib8 h ((p >>> 20) % 16) <<< (4 * (7 - h2))) +
  (getNib8 h ((p >>> 16) % 16) <<< (4 * (7 - h3))) +
  (getNib8 h ((p >>> 12) % 16) <<< (4 * (7 - h4))) +
  (getNib8 h ((p >>> 8) % 16) <<< (4 * (7 - h5))) +
  (getNib8 h ((p >>> 4) % 16) <<< (4 * (7 - h6))) +
  (getNib8 h (p % 16) <<< (4 * (7 - h7)))

def conjPacked9 (p h : Nat) : Nat :=
  let h0 := (h >>> 32) % 16
  let h1 := (h >>> 28) % 16
  let h2 := (h >>> 24) % 16
  let h3 := (h >>> 20) % 16
  let h4 := (h >>> 16) % 16
  let h5 := (h >>> 12) % 16
  let h6 := (h >>> 8) % 16
  let h7 := (h >>> 4) % 16
  let h8 := h % 16
  (getNib9 h ((p >>> 32) % 16) <<< (4 * (8 - h0))) +
  (getNib9 h ((p >>> 28) % 16) <<< (4 * (8 - h1))) +
  (getNib9 h ((p >>> 24) % 16) <<< (4 * (8 - h2))) +
  (getNib9 h ((p >>> 20) % 16) <<< (4 * (8 - h3))) +
  (getNib9 h ((p >>> 16) % 16) <<< (4 * (8 - h4))) +
  (getNib9 h ((p >>> 12) % 16) <<< (4 * (8 - h5))) +
  (getNib9 h ((p >>> 8) % 16) <<< (4 * (8 - h6))) +
  (getNib9 h ((p >>> 4) % 16) <<< (4 * (8 - h7))) +
  (getNib9 h (p % 16) <<< (4 * (8 - h8)))

@[inline] def conjPacked (n p h : Nat) : Nat :=
  if n == 6 then conjPacked6 p h
  else if n == 8 then conjPacked8 p h
  else if n == 9 then conjPacked9 p h
  else compPacked n h (compPacked n p (invPacked n h))

/-- Unrolled 8-element permutation struct for zero-bit-shift kernel conjugation on `S_8`. -/
structure P8 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat
  deriving Repr, DecidableEq

@[inline] def P8.get (p : P8) : Nat → Nat
  | 0 => p.a0 | 1 => p.a1 | 2 => p.a2 | 3 => p.a3
  | 4 => p.a4 | 5 => p.a5 | 6 => p.a6 | _ => p.a7

@[inline] def P8.ofPacked (p : Nat) : P8 :=
  ⟨(p >>> 28) % 16, (p >>> 24) % 16, (p >>> 20) % 16, (p >>> 16) % 16,
   (p >>> 12) % 16, (p >>> 8) % 16, (p >>> 4) % 16, p % 16⟩

@[inline] def cmpConjP8 (p r h hi : P8) : Nat :=
  let c0 := h.get (p.get hi.a0)
  if c0 < r.a0 then 0 else if c0 > r.a0 then 2 else
  let c1 := h.get (p.get hi.a1)
  if c1 < r.a1 then 0 else if c1 > r.a1 then 2 else
  let c2 := h.get (p.get hi.a2)
  if c2 < r.a2 then 0 else if c2 > r.a2 then 2 else
  let c3 := h.get (p.get hi.a3)
  if c3 < r.a3 then 0 else if c3 > r.a3 then 2 else
  let c4 := h.get (p.get hi.a4)
  if c4 < r.a4 then 0 else if c4 > r.a4 then 2 else
  let c5 := h.get (p.get hi.a5)
  if c5 < r.a5 then 0 else if c5 > r.a5 then 2 else
  let c6 := h.get (p.get hi.a6)
  if c6 < r.a6 then 0 else if c6 > r.a6 then 2 else
  let c7 := h.get (p.get hi.a7)
  if c7 < r.a7 then 0 else if c7 > r.a7 then 2 else 1

/-- Unrolled 9-element permutation struct for zero-bit-shift kernel conjugation on `S_9`. -/
structure P9 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat
  a8 : Nat
  deriving Repr, DecidableEq

@[inline] def P9.get (p : P9) : Nat → Nat
  | 0 => p.a0 | 1 => p.a1 | 2 => p.a2 | 3 => p.a3 | 4 => p.a4
  | 5 => p.a5 | 6 => p.a6 | 7 => p.a7 | _ => p.a8

@[inline] def P9.ofPacked (p : Nat) : P9 :=
  ⟨(p >>> 32) % 16, (p >>> 28) % 16, (p >>> 24) % 16, (p >>> 20) % 16,
   (p >>> 16) % 16, (p >>> 12) % 16, (p >>> 8) % 16, (p >>> 4) % 16, p % 16⟩

@[inline] def cmpConjP9 (p r h hi : P9) : Nat :=
  let c0 := h.get (p.get hi.a0)
  if c0 < r.a0 then 0 else if c0 > r.a0 then 2 else
  let c1 := h.get (p.get hi.a1)
  if c1 < r.a1 then 0 else if c1 > r.a1 then 2 else
  let c2 := h.get (p.get hi.a2)
  if c2 < r.a2 then 0 else if c2 > r.a2 then 2 else
  let c3 := h.get (p.get hi.a3)
  if c3 < r.a3 then 0 else if c3 > r.a3 then 2 else
  let c4 := h.get (p.get hi.a4)
  if c4 < r.a4 then 0 else if c4 > r.a4 then 2 else
  let c5 := h.get (p.get hi.a5)
  if c5 < r.a5 then 0 else if c5 > r.a5 then 2 else
  let c6 := h.get (p.get hi.a6)
  if c6 < r.a6 then 0 else if c6 > r.a6 then 2 else
  let c7 := h.get (p.get hi.a7)
  if c7 < r.a7 then 0 else if c7 > r.a7 then 2 else
  let c8 := h.get (p.get hi.a8)
  if c8 < r.a8 then 0 else if c8 > r.a8 then 2 else 1

def parityList : List Nat → Int
  | [] => 1
  | x :: xs =>
    let invs := xs.countP (fun y => x > y)
    let sub := parityList xs
    if invs % 2 == 0 then sub else -sub

def parityPacked (n p : Nat) : Int :=
  parityList (unpackPerm n p)

def cycleShapePacked (n p : Nat) : List Nat :=
  let rec trace (fuel cur start acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let nxt := getNib n p cur
      if nxt == start then acc + 1 else trace f nxt start (acc + 1)
  let rec mark (fuel cur start vis : Nat) : Nat :=
    match fuel with
    | 0 => vis
    | f + 1 =>
      let vis' := vis ||| (1 <<< cur)
      let nxt := getNib n p cur
      if nxt == start then vis' else mark f nxt start vis'
  let (_, parts) := (List.range n).foldl (fun (st : Nat × List Nat) i =>
    let (vis, acc) := st
    if (vis >>> i) % 2 == 1 then (vis, acc)
    else
      let len := trace n i i 0
      let vis' := mark n i i vis
      (vis', len :: acc)
  ) (0, [])
  sortNatDesc parts

def movedCyclesPacked (n p : Nat) : List (List Nat) :=
  let rec collect (fuel cur start : Nat) (acc : List Nat) : List Nat :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      let nxt := getNib n p cur
      if nxt == start then (cur :: acc).reverse else collect f nxt start (cur :: acc)
  let (_, res) := (List.range n).foldl (fun (st : Nat × List (List Nat)) i =>
    let (vis, acc) := st
    if (vis >>> i) % 2 == 1 then (vis, acc)
    else
      let cyc := collect n i i []
      let vis' := cyc.foldl (fun v x => v ||| (1 <<< x)) vis
      if cyc.length > 1 then (vis', cyc :: acc) else (vis', acc)
  ) (0, [])
  res.reverse

/-! ### Sorted-list merge sort and strict-order check -/

def mergeAscAux : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _ => []
  | _, [], ys => ys
  | _, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
    if x.1 < y.1 then x :: mergeAscAux f xs (y :: ys)
    else if y.1 < x.1 then y :: mergeAscAux f (x :: xs) ys
    else x :: mergeAscAux f xs ys

def sortPairsByFirstList (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  let rec pairMerge : List (List (Nat × Nat)) → List (List (Nat × Nat))
    | [] => []
    | [a] => [a]
    | a :: b :: rest => mergeAscAux (a.length + b.length + 1) a b :: pairMerge rest
  let rec go : Nat → List (List (Nat × Nat)) → List (Nat × Nat)
    | _, [] => []
    | _, [a] => a
    | 0, _ => []
    | f + 1, ls => go f (pairMerge ls)
  go 16 (xs.map fun x => [x])

def sortPairsByFirst (xs : List (Nat × Nat)) : Array (Nat × Nat) :=
  (sortPairsByFirstList xs).toArray

def isStrictlySortedList {α : Type} : List (Nat × α) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => x.1 < y.1 && isStrictlySortedList (y :: rest)

/-! ### First-principles construction of `PGL_2(5)`, `PSL_2(5)`, `ASL(3,2)`, and `P\Gamma L_2(8)` -/

def gf8Mul (a b : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, out => out
    | f + 1, aa, bb, out =>
      if bb == 0 then out
      else
        let out' := if bb % 2 == 1 then out ^^^ aa else out
        let aa1 := aa <<< 1
        let aa' := if (aa1 / 8) % 2 == 1 then aa1 ^^^ 11 else aa1
        go f aa' (bb >>> 1) out'
  go 4 a b 0

def gf8Inv (x : Nat) : Nat :=
  match (List.range' 1 7).find? (fun y => gf8Mul x y == 1) with
  | some y => y
  | none => 0

def f5Inv (x : Nat) : Nat :=
  match (List.range' 1 4).find? (fun y => (x * y) % 5 == 1) with
  | some y => y
  | none => 0

def buildPGL25 : Array (Nat × Nat) :=
  let raw : List (Nat × Nat) :=
    ([0, 1] : List Nat).flatMap fun a =>
      let bs := if a == 1 then List.range 5 else [1]
      bs.flatMap fun b =>
        (List.range 5).flatMap fun c =>
          (List.range 5).filterMap fun d =>
            let det := (a * d + 25 - b * c) % 5
            if det == 0 then none
            else
              let pts := (List.range 5).map fun x =>
                let u := (a * x + b) % 5
                let v := (c * x + d) % 5
                if v == 0 then 5 else (u * f5Inv v) % 5
              let infPt := if c == 0 then 5 else (a * f5Inv c) % 5
              let lbl := if det == 1 || det == 4 then 0 else 1
              some (packPerm (pts ++ [infPt]), lbl)
  sortPairsByFirst raw

def buildPSL25 : Array (Nat × Nat) :=
  (buildPGL25.toList.filter fun (_, lbl) => lbl == 0).toArray

def buildASL32 : Array (Nat × Nat) :=
  let raw : List (Nat × Nat) :=
    (List.range' 1 7).flatMap fun b =>
      (List.range' 1 7).flatMap fun c =>
        if c == b then []
        else
          let bc := b ^^^ c
          (List.range' 1 7).flatMap fun d =>
            if d == b || d == c || d == bc then []
            else
              let lin := [0, b, c, bc, d, b ^^^ d, c ^^^ d, bc ^^^ d]
              (List.range 8).map fun t =>
                (packPerm (lin.map fun x => x ^^^ t), 0)
  sortPairsByFirst raw

def buildPGammaL28 : Array (Nat × Nat) :=
  let frob : Nat := packPerm ((List.range 8).map (fun x => gf8Mul x x) ++ [8])
  let raw : List (Nat × Nat) :=
    ([0, 1] : List Nat).flatMap fun a =>
      let bs := if a == 1 then List.range 8 else [1]
      bs.flatMap fun b =>
        (List.range 8).flatMap fun c =>
          (List.range 8).flatMap fun d =>
            let ad := gf8Mul a d
            let bc := gf8Mul b c
            if ad == bc then []
            else
              let pts := (List.range 8).map fun x =>
                let u := gf8Mul a x ^^^ b
                let v := gf8Mul c x ^^^ d
                if v == 0 then 8 else gf8Mul u (gf8Inv v)
              let infPt := if c == 0 then 8 else gf8Mul a (gf8Inv c)
              let p0 := packPerm (pts ++ [infPt])
              let p1 := compPacked9 frob p0
              let p2 := compPacked9 frob p1
              [(p0, 0), (p1, 1), (p2, 2)]
  sortPairsByFirst raw

/-! ### Group law, double transitivity, and complete character-table verifier (O(log |G|) via BST!) -/

def verifyGroupLaw (n expectedOrder modulus : Nat) (G : Array (Nat × Nat))
    (genIdxs : List Nat) (checkParity : Bool) : Bool :=
  let gList := G.toList
  if gList.length != expectedOrder || !isStrictlySortedList gList || genIdxs.isEmpty then false
  else
    match gList with
    | [] => false
    | head :: _ =>
      if head != (idPacked n, 0) then false
      else
        let gTree : BTree (Nat × Nat) := BTree.ofList 11 gList
        let indexed : List (Nat × (Nat × Nat)) := (gList.zip (List.range expectedOrder)).map fun ((p, lbl), i) => (p, (i, lbl))
        let gBST : BST (Nat × Nat) := BST.ofSortedList indexed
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
        let rec bfs (fuel : Nat) (frontier : List Nat) (vis : IntTree) (cnt : Nat) : Nat :=
          match fuel with
          | 0 => cnt
          | f + 1 =>
            if frontier.isEmpty then cnt
            else
              let (nextF, vis', cnt') := frontier.foldl (fun (st : List Nat × IntTree × Nat) hIdx =>
                let (nf, tr, c) := st
                let h := (BTree.getD (0, 0) 11 hIdx gTree).1
                gens.foldl (fun (st2 : List Nat × IntTree × Nat) (g, _) =>
                  let (nf2, tr2, c2) := st2
                  match BST.find? (compPacked n g h) gBST with
                  | none => (nf2, tr2, c2)
                  | some (idx, _) =>
                    if IntTree.getAt 11 idx tr2 == 0 then
                      (idx :: nf2, IntTree.addAt 11 idx 1 tr2, c2 + 1)
                    else (nf2, tr2, c2)) (nf, tr, c)) ([], vis, cnt)
              bfs f nextF vis' cnt'
        let reached := bfs (expectedOrder + 1) [0] (IntTree.addAt 11 0 1 (IntTree.mkZero 11)) 1
        allValid && closedOk && reached == expectedOrder

def verifyDoubleTransitive (n : Nat) (G : Array (Nat × Nat)) : Bool :=
  let mask := G.toList.foldl (fun m (p, _) =>
    let a := getNib n p 0
    let b := getNib n p 1
    if a != b then m ||| (1 <<< (a * n + b)) else m) 0
  let expected := (List.range n).foldl (fun m a =>
    (List.range n).foldl (fun m2 b =>
      if a != b then m2 ||| (1 <<< (a * n + b)) else m2) m) 0
  mask == expected

def verifyClassesAndCharTable (n : Nat) (G : Array (Nat × Nat)) (genIdxs : List Nat)
    (classReps : Array (Nat × Nat)) (classIdOfG : Array Nat)
    (trace normConst : Int) (isImag : Bool)
    (charTable : Array (Array QuadElem)) : Bool :=
  let gList := G.toList
  let gSize := gList.length
  let cidList := classIdOfG.toList
  let creps := classReps.toList
  let kCount := creps.length
  let ctab := charTable.toList.map (·.toList)
  if cidList.length != gSize || ctab.length != kCount then false
  else
    let gTree : BTree (Nat × Nat) := BTree.ofList 11 gList
    -- BST maps packed perm p -> classIdx directly in O(log |G|) <= 11 steps!
    let pToCls : BST Nat := BST.ofSortedList ((gList.zip cidList).map fun ((p, _), c) => (p, c))
    let gens := genIdxs.map fun gi => (BTree.getD (0, 0) 11 gi gTree).1
    let idOk := match creps with | [] => false | (r0, _) :: _ => r0 == idPacked n
    let repsStrict := isStrictlySortedList creps &&
      (creps.zip (List.range kCount)).all fun ((rep, sz), c) =>
        sz > 0 && BST.find? rep pToCls == some c
    let invarOk := (gList.zip cidList).all fun ((p, _), c) =>
      c < kCount && gens.all fun g => BST.find? (conjPacked n p g) pToCls == some c
    -- Fiber counts in a single pass via IntTree
    let cntTr := cidList.foldl (fun tr c => IntTree.addAt 4 c 1 tr) (IntTree.mkZero 4)
    let countsOk := (creps.zip (List.range kCount)).all fun ((rep, expectedSz), c) =>
      let fiberCnt := IntTree.getAt 4 c cntTr
      let stab := gList.foldl (fun acc (h, _) => if conjPacked n rep h == rep then acc + 1 else acc) 0
      fiberCnt == (expectedSz : Int) && stab > 0 && gSize % stab == 0 && gSize / stab == expectedSz
    if !(idOk && repsStrict && invarOk && countsOk) then false
    else
      let invCls : List Nat := creps.map fun (rep, _) =>
        match BST.find? (invPacked n rep) pToCls with
        | none => kCount
        | some c => c
      let invClsOk := invCls.all (· < kCount)
      let structK : List IntTree := creps.map fun (repK, _) =>
        (gList.zip cidList).foldl (fun tr ((g, _), i) =>
          let prodP := compPacked n (invPacked n g) repK
          match BST.find? prodP pToCls with
          | none => tr
          | some j => IntTree.addAt 8 (i * 16 + j) 1 tr) (IntTree.mkZero 8)
      let sizes : List Int := creps.map fun (_, sz) => (sz : Int)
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
              let rhs := (structK.zip (List.range kCount)).foldl (fun acc (trK, k) =>
                let nijk : Int := IntTree.getAt 8 (i * 16 + j) trK
                if nijk == 0 then acc
                else qadd acc (qscale (d * nijk * sizes.getD k 0) (row.getD k (0, 0)))) (0, 0)
              lhs == rhs
          let rowOrthOk := (ctab.zip (List.range kCount)).all fun (other, v) =>
            let dot := (List.range kCount).foldl (fun acc i =>
              let prod := qmul trace normConst (row.getD i (0, 0)) (qstar trace isImag (other.getD i (0, 0)))
              qadd acc (qscale (sizes.getD i 0) prod)) (0, 0)
            let expected : QuadElem := if u == v then ((gSize : Int), 0) else (0, 0)
            dot == expected
          starOk && algOk && rowOrthOk
      let colOrthOk := (List.range kCount).all fun i =>
        let si := (creps.getD i (0, 0)).2
        (List.range kCount).all fun j =>
          let dot := ctab.foldl (fun acc row =>
            qadd acc (qmul trace normConst (row.getD i (0, 0)) (qstar trace isImag (row.getD j (0, 0))))) (0, 0)
          let expected : QuadElem := if i == j then (((gSize / si) : Int), 0) else (0, 0)
          dot == expected
      invClsOk && degSqSum == (gSize : Int) && rowsOk && colOrthOk

/-! ### Canonical lex-minimal Hermitian orbit-stabilizer verification (pure `List` + `P8`/`P9`) -/

abbrev OrbitRec := Nat × Nat × Nat × Nat

def verifyOrbitRange (n : Nat) (G : Array (Nat × Nat)) (allShapes : Array (List Nat))
    (orbits : Array OrbitRec) (startIdx count : Nat) : Bool :=
  let gList := G.toList
  let gSize := gList.length
  let shList := allShapes.toList
  let orbList := orbits.toList
  let slice := (orbList.drop startIdx).take count
  let prevRepOpt := if startIdx == 0 then none else (orbList.drop (startIdx - 1)).head?.map (·.1)
  let (ok, _) := slice.foldl (fun (st : Bool × Option Nat) (rep, sz, pairP1, shIdx) =>
    let (accOk, prevOpt) := st
    if !accOk then (false, some rep)
    else
      let strictPrev := match prevOpt with | none => true | some pr => pr < rep
      let shOk := cycleShapePacked n rep == shList.getD shIdx []
      let repInv := invPacked n rep
      let (lexOk, stab0, stab1) := gList.foldl (fun (s : Bool × Nat × Nat) (h, _) =>
        let (ok2, s0, s1) := s
        if !ok2 then (false, s0, s1)
        else
          let c0 := conjPacked n rep h
          let c1 := conjPacked n repInv h
          if c0 < rep || c1 < rep then (false, s0, s1)
          else (true, s0 + (if c0 == rep then 1 else 0), s1 + (if c1 == rep then 1 else 0))) (true, 0, 0)
      let sizeOk :=
        if pairP1 == 0 then stab0 > 0 && stab1 > 0 && gSize % stab0 == 0 && gSize / stab0 == sz
        else stab0 > 0 && stab1 == 0 && gSize % stab0 == 0 && (2 * gSize) / stab0 == sz
      (strictPrev && shOk && lexOk && sizeOk, some rep)) (true, prevRepOpt)
  ok

def verifyOrbitRange8P8 (GP8 : Array (P8 × P8)) (allShapes : Array (List Nat))
    (orbits : Array OrbitRec) (startIdx count : Nat) : Bool :=
  let gList := GP8.toList
  let gSize := gList.length
  let shList := allShapes.toList
  let orbList := orbits.toList
  let slice := (orbList.drop startIdx).take count
  let prevRepOpt := if startIdx == 0 then none else (orbList.drop (startIdx - 1)).head?.map (·.1)
  let (ok, _) := slice.foldl (fun (st : Bool × Option Nat) (rep, sz, pairP1, shIdx) =>
    let (accOk, prevOpt) := st
    if !accOk then (false, some rep)
    else
      let strictPrev := match prevOpt with | none => true | some pr => pr < rep
      let shOk := cycleShapePacked 8 rep == shList.getD shIdx []
      let rP := P8.ofPacked rep
      let rInvP := P8.ofPacked (invPacked8 rep)
      let (lexOk, stab0, stab1) := gList.foldl (fun (s : Bool × Nat × Nat) (h, hi) =>
        let (ok2, s0, s1) := s
        if !ok2 then (false, s0, s1)
        else
          let cmp0 := cmpConjP8 rP rP h hi
          if cmp0 == 0 then (false, s0, s1)
          else
            let cmp1 := cmpConjP8 rInvP rP h hi
            if cmp1 == 0 then (false, s0, s1)
            else (true, s0 + (if cmp0 == 1 then 1 else 0), s1 + (if cmp1 == 1 then 1 else 0))) (true, 0, 0)
      let sizeOk :=
        if pairP1 == 0 then stab0 > 0 && stab1 > 0 && gSize % stab0 == 0 && gSize / stab0 == sz
        else stab0 > 0 && stab1 == 0 && gSize % stab0 == 0 && (2 * gSize) / stab0 == sz
      (strictPrev && shOk && lexOk && sizeOk, some rep)) (true, prevRepOpt)
  ok

def verifyOrbitRange9P9 (GP9 : Array (P9 × P9)) (allShapes : Array (List Nat))
    (orbits : Array OrbitRec) (startIdx count : Nat) : Bool :=
  let gList := GP9.toList
  let gSize := gList.length
  let shList := allShapes.toList
  let orbList := orbits.toList
  let slice := (orbList.drop startIdx).take count
  let prevRepOpt := if startIdx == 0 then none else (orbList.drop (startIdx - 1)).head?.map (·.1)
  let (ok, _) := slice.foldl (fun (st : Bool × Option Nat) (rep, sz, pairP1, shIdx) =>
    let (accOk, prevOpt) := st
    if !accOk then (false, some rep)
    else
      let strictPrev := match prevOpt with | none => true | some pr => pr < rep
      let shOk := cycleShapePacked 9 rep == shList.getD shIdx []
      let rP := P9.ofPacked rep
      let rInvP := P9.ofPacked (invPacked9 rep)
      let (lexOk, stab0, stab1) := gList.foldl (fun (s : Bool × Nat × Nat) (h, hi) =>
        let (ok2, s0, s1) := s
        if !ok2 then (false, s0, s1)
        else
          let cmp0 := cmpConjP9 rP rP h hi
          if cmp0 == 0 then (false, s0, s1)
          else
            let cmp1 := cmpConjP9 rInvP rP h hi
            if cmp1 == 0 then (false, s0, s1)
            else (true, s0 + (if cmp0 == 1 then 1 else 0), s1 + (if cmp1 == 1 then 1 else 0))) (true, 0, 0)
      let sizeOk :=
        if pairP1 == 0 then stab0 > 0 && stab1 > 0 && gSize % stab0 == 0 && gSize / stab0 == sz
        else stab0 > 0 && stab1 == 0 && gSize % stab0 == 0 && (2 * gSize) / stab0 == sz
      (strictPrev && shOk && lexOk && sizeOk, some rep)) (true, prevRepOpt)
  ok

def verifyOrbitTotals (n expectedReal expectedPairs : Nat) (allShapes : Array (List Nat))
    (orbits : Array OrbitRec) : Bool :=
  let orbList := orbits.toList
  let shList := allShapes.toList
  let total := orbList.foldl (fun acc (_, sz, _, _) => acc + sz) 0
  let idOk := match orbList with
    | (rep, sz, pairP1, _) :: _ => rep == idPacked n && sz == 1 && pairP1 == 0
    | [] => false
  let (pairsOk, pairCnt) := orbList.foldl (fun (st : Bool × Nat) (_, _, pairP1, _) =>
    let (ok, cnt) := st
    if pairP1 == 0 then (ok, cnt)
    else (ok && pairP1 == cnt + 1, cnt + 1)) (true, 0)
  let shSumTr := orbList.foldl (fun tr (_, sz, _, idx) => IntTree.addAt 6 idx (sz : Int) tr) (IntTree.mkZero 6)
  let shapeOk := (shList.zip (List.range shList.length)).all fun (sh, si) =>
    IntTree.getAt 6 si shSumTr == (classSize sh : Int)
  orbList.length == expectedReal && idOk && pairsOk && pairCnt == expectedPairs &&
  total == factorial n && shapeOk

/-! ### Exact sparse positive linear-combination identity verifiers (O(log R) via BTree + IntTree!) -/

def verifyPositiveIdentity (treeDepth dim : Nat) (rows : Array (Nat × Option Nat × List (Nat × Int)))
    (basisIdxs : List Nat) (weights : List Nat) (commonDen targetDen targetDim : Nat)
    (targetTree : IntTree) : Bool :=
  let rowList := rows.toList
  let rowCnt := rowList.length
  if commonDen == 0 || targetDen == 0 || basisIdxs.isEmpty ||
     basisIdxs.length != weights.length || targetDim != dim then false
  else if basisIdxs.eraseDups.length != basisIdxs.length then false
  else
    let rowTree := BTree.ofList 9 rowList
    let pairs := basisIdxs.zip weights
    let validMeta := pairs.all fun (ri, w) =>
      if ri ≥ rowCnt || w == 0 then false
      else
        let (rDen, bOpt, ents) := BTree.getD (0, none, []) 9 ri rowTree
        rDen == 1 && bOpt.isNone && ents.all fun (c, v) => c < dim && (c != 0 || v == 0)
    if !validMeta then false
    else
      let tr := pairs.foldl (fun t (ri, w) =>
        let wi : Int := (w : Int)
        let ents := (BTree.getD (1, none, []) 9 ri rowTree).2.2
        ents.foldl (fun t2 (c, v) =>
          IntTree.addAt treeDepth c (wi * v) t2) t) (IntTree.mkZero treeDepth)
      let tDenI : Int := (targetDen : Int)
      let cDenI : Int := (commonDen : Int)
      (List.range dim).all fun c =>
        IntTree.getAt treeDepth c tr * tDenI == cDenI * IntTree.getAt 9 c targetTree

def verifyPositiveAbsIdentity (treeDepth realCnt : Nat) (budgetOrbits : Array Nat)
    (rows : Array (Nat × Option Nat × List (Nat × Int)))
    (basisIdxs : List Nat) (weights : List Nat) (commonDen targetDen targetDim : Nat)
    (targetTree : IntTree) : Bool :=
  let bList := budgetOrbits.toList
  let budgetCnt := bList.length
  let dim := realCnt + budgetCnt
  let rowList := rows.toList
  let rowCnt := rowList.length
  let findBudgetIdx (o : Nat) : Option Nat :=
    (bList.zip (List.range budgetCnt)).find? (fun (bo, _) => bo == o) |>.map (·.2)
  if commonDen == 0 || targetDen == 0 || basisIdxs.isEmpty ||
     basisIdxs.length != weights.length || targetDim != dim then false
  else if basisIdxs.eraseDups.length != basisIdxs.length then false
  else
    let rowTree := BTree.ofList 9 rowList
    let pairs := basisIdxs.zip weights
    let validMeta := pairs.all fun (ri, w) =>
      if ri ≥ rowCnt || w == 0 then false
      else
        let (rDen, bOpt, ents) := BTree.getD (0, none, []) 9 ri rowTree
        let bOk := match bOpt with | none => true | some o => (findBudgetIdx o).isSome
        rDen > 0 && bOk && ents.all fun (c, v) => c < realCnt && (c != 0 || v == 0)
    if !validMeta then false
    else
      let tr := pairs.foldl (fun t (ri, w) =>
        let wi : Int := (w : Int)
        let (rDen, bOpt, ents) := BTree.getD (1, none, []) 9 ri rowTree
        let t1 := ents.foldl (fun t2 (c, v) => IntTree.addAt treeDepth c (wi * v) t2) t
        match bOpt with
        | none => t1
        | some o =>
          match findBudgetIdx o with
          | none => t1
          | some bi => IntTree.addAt treeDepth (realCnt + bi) (wi * (rDen : Int)) t1) (IntTree.mkZero treeDepth)
      let tDenI : Int := (targetDen : Int)
      let cDenI : Int := (commonDen : Int)
      (List.range dim).all fun c =>
        IntTree.getAt treeDepth c tr * tDenI == cDenI * IntTree.getAt 9 c targetTree

/-- Verify a sorted array of permutation orbit witnesses `(perm, orbIdx, isNeg, gIdx)` in O(log |G|) via BTree. -/
def verifyOrbitWitnessTable (n : Nat) (G : Array (Nat × Nat)) (orbits : Array OrbitRec)
    (table : Array (Nat × Nat × Bool × Nat)) : Bool :=
  let gList := G.toList
  let gSize := gList.length
  let gTree := BTree.ofList 11 gList
  let orbList := orbits.toList
  let oSize := orbList.length
  let oTree := BTree.ofList 8 orbList
  let tList := table.toList
  isStrictlySortedList (tList.map fun (p, r) => (p, r)) &&
  tList.all fun (p, o, isNeg, gi) =>
    if !isValidPerm n p || o ≥ oSize || gi ≥ gSize then false
    else
      let (rep, _, pairP1, _) := BTree.getD (0, 0, 0, 0) 8 o oTree
      let h := (BTree.getD (0, 0) 11 gi gTree).1
      if !isNeg then conjPacked n rep h == p
      else pairP1 > 0 && conjPacked n (invPacked n rep) h == p

def buildWitnessBST (table : Array (Nat × Nat × Bool × Nat)) : BST (Nat × Bool) :=
  BST.ofSortedList (table.toList.map fun (p, o, isNeg, _) => (p, (o, isNeg)))

def lookupOrbitWitness (bst : BST (Nat × Bool)) (key : Nat) : Option (Nat × Bool) :=
  BST.find? key bst

/-! ### First-principles target derivation from verified group + character table + orbits -/

def verifyGroupOrbitWitnesses (n : Nat) (G : Array (Nat × Nat)) (orbits : Array OrbitRec)
    (gOrbitWits : Array (Nat × Bool × Nat)) : Bool :=
  let gList := G.toList
  let gSize := gList.length
  let wList := gOrbitWits.toList
  if wList.length != gSize then false
  else
    let gTree := BTree.ofList 11 gList
    let orbList := orbits.toList
    let oSize := orbList.length
    let oTree := BTree.ofList 8 orbList
    (gList.zip wList).all fun ((g, _), (o, isNeg, hi)) =>
      if o ≥ oSize || hi ≥ gSize then false
      else
        let (rep, _, pairP1, _) := BTree.getD (0, 0, 0, 0) 8 o oTree
        let h := (BTree.getD (0, 0) 11 hi gTree).1
        if !isNeg then conjPacked n rep h == g
        else pairP1 > 0 && conjPacked n (invPacked n rep) h == g

def computeSignedTarget (orbits : Array OrbitRec) (classIdOfG : Array Nat)
    (charRow : Array QuadElem) (gOrbitWits : Array (Nat × Bool × Nat))
    (slopeNum slopeDen : Nat) (hermitian : Bool) : Nat × Nat × IntTree :=
  let orbList := orbits.toList
  let realCnt := orbList.length
  let pairCnt := orbList.foldl (fun acc (_, _, p1, _) => if p1 > 0 then acc + 1 else acc) 0
  let dim := if hermitian then realCnt + pairCnt else realCnt
  let tDen := 2 * slopeDen
  let sNumI : Int := (slopeNum : Int)
  let sDenI : Int := (slopeDen : Int)
  let oTree := BTree.ofList 8 orbList
  let cRowList := charRow.toList
  let tr0 := (orbList.zip (List.range realCnt)).foldl (fun tr ((_, sz, _, _), o) =>
    if o == 0 then tr else IntTree.addAt 9 o (2 * sNumI * (sz : Int)) tr) (IntTree.mkZero 9)
  let tr1 := (gOrbitWits.toList.zip classIdOfG.toList).foldl (fun tr ((o, isNeg, _), c) =>
    if o == 0 then tr
    else
      let (a, b) := cRowList.getD c (0, 0)
      let trA := IntTree.addAt 9 o (-(sDenI * (2 * a - b))) tr
      if hermitian && b != 0 then
        let pairP1 := (BTree.getD (0, 0, 0, 0) 8 o oTree).2.2.1
        let imagIdx := realCnt + (pairP1 - 1)
        let delta := if !isNeg then sDenI * b else -(sDenI * b)
        IntTree.addAt 9 imagIdx delta trA
      else trA) tr0
  (tDen, dim, tr1)

def computeAbsoluteTarget (orbits : Array OrbitRec) (classIdOfG : Array Nat)
    (profile : Array (Int × Nat)) (gOrbitWits : Array (Nat × Bool × Nat))
    (slopeNum slopeDen : Nat) (budgetOrbits : Array Nat) : Nat × Nat × IntTree :=
  let orbList := orbits.toList
  let realCnt := orbList.length
  let bList := budgetOrbits.toList
  let dim := realCnt + bList.length
  let profList := profile.toList
  let profDen := profList.foldl (fun acc (_, d) => Nat.lcm acc d) 1
  let tDen := Nat.lcm slopeDen profDen
  let scaleSlope : Int := ((tDen / slopeDen) : Int) * (slopeNum : Int)
  let tr0 := (orbList.zip (List.range realCnt)).foldl (fun tr ((_, sz, _, _), o) =>
    if o == 0 then tr else IntTree.addAt 9 o (scaleSlope * (sz : Int)) tr) (IntTree.mkZero 9)
  let massTree := (gOrbitWits.toList.zip classIdOfG.toList).foldl (fun tr ((o, _, _), c) =>
    if o == 0 then tr
    else
      let (wn, wd) := profList.getD c (0, 1)
      if wn == 0 then tr
      else IntTree.addAt 9 o (wn * ((tDen / wd) : Int)) tr) (IntTree.mkZero 9)
  let tr1 := (bList.zip (List.range bList.length)).foldl (fun tr (o, bi) =>
    IntTree.addAt 9 (realCnt + bi) (IntTree.getAt 9 o massTree) tr) tr0
  (tDen, dim, tr1)

/-! ### First-principles central, involution, and subforest routing row verifiers -/

def verifyCentralRow (n : Nat) (allShapes : Array (List Nat)) (orbits : Array OrbitRec)
    (word : List CentralAtom) (scaleNum scaleDen : Nat) (storedRow : List (Nat × Int)) : Bool :=
  if scaleNum == 0 || scaleDen == 0 || !CentralWord.valid n word then false
  else
    let poly := evalCentralWord word
    if polyAtIdentity n poly != 0 then false
    else
      let scale : Q := q (scaleNum : Int) scaleDen
      let shList := allShapes.toList
      let orbList := orbits.toList
      let tr := storedRow.foldl (fun t (c, v) => IntTree.addAt 9 c v t) (IntTree.mkZero 9)
      (orbList.zip (List.range orbList.length)).all fun ((_, sz, _, shIdx), o) =>
        let sh := shList.getD shIdx []
        let rowVal : Q := match poly.find? (fun (s, _) => s == sh) with
          | none => 0
          | some (_, v) => v * q (sz : Int) (classSize sh)
        decide (rowVal * scale == ((IntTree.getAt 9 o tr : Int) : Q))

def verifyInvolutionRow (n : Nat) (orbits : Array OrbitRec) (o : Nat) (storedRow : List (Nat × Int)) : Bool :=
  let orbList := orbits.toList
  if o == 0 || o ≥ orbList.length then false
  else
    let rep := (orbList.getD o (0, 0, 0, 0)).1
    let cs := movedCyclesPacked n rep
    !cs.isEmpty && cs.all (fun c => c.length == 2) && storedRow == [(o, 1)]

/-! ### First-principles subforest routing row evaluator (`1, 2, 3, T, Q` tiles & cycle mixtures) -/

def setNib (n p i v : Nat) : Nat :=
  let shift := 4 * (n - 1 - i)
  let old := (p >>> shift) % 16
  p - (old <<< shift) + (v <<< shift)

def applyCycleList (n : Nat) (p : Nat) (src dst : List Nat) : Nat :=
  (src.zip dst).foldl (fun acc (i, j) => setNib n acc i j) p

def permsOf : List Nat → List (List Nat)
  | [] => [[]]
  | xs =>
    let rec go : Nat → List Nat → List (List Nat)
      | 0, _ => []
      | _, [] => [[]]
      | f + 1, ls =>
        (List.range ls.length).flatMap fun i =>
          let x := ls.getD i 0
          let rest := ls.take i ++ ls.drop (i + 1)
          (go f rest).map (x :: ·)
    go (xs.length + 1) xs

def combinePermMap (n : Nat) (a b : List (Nat × Q)) : List (Nat × Q) :=
  let insert (acc : List (Nat × Q)) (kv : Nat × Q) : List (Nat × Q) :=
    let (k, v) := kv
    if v == 0 then acc
    else
      let rec go : List (Nat × Q) → List (Nat × Q)
        | [] => [(k, v)]
        | (k', v') :: rest =>
          if k == k' then
            let s := v' + v
            if s == 0 then rest else (k', s) :: rest
          else (k', v') :: go rest
      go acc
  a.foldl (fun acc (p1, w1) =>
    b.foldl (fun acc2 (p2, w2) =>
      insert acc2 (compPacked n p1 p2, w1 * w2)) acc) []

def tileTerms (n tile : Nat) (verts : List Nat) : List (Nat × Q) :=
  let idP := idPacked n
  if tile == 0 then [(idP, 1)]
  else if tile == 1 then
    match verts with
    | [a, b] => [(applyCycleList n idP [a, b] [b, a], 1)]
    | _ => []
  else if tile == 2 then
    match verts with
    | [a, b, c] =>
      [(applyCycleList n idP [a, b] [b, a], q 1 4),
       (applyCycleList n idP [b, c] [c, b], q 1 4),
       (applyCycleList n idP [a, b, c] [b, c, a], q 1 4),
       (applyCycleList n idP [a, b, c] [c, a, b], q 1 4)]
    | _ => []
  else if tile == 3 && verts.length == 3 then
    (permsOf verts).filterMap fun dst =>
      if dst == verts then none else some (applyCycleList n idP verts dst, q 1 4)
  else if tile == 4 && verts.length == 4 then
    (permsOf verts).filterMap fun dst =>
      if dst == verts then none else some (applyCycleList n idP verts dst, q 1 8)
  else []

def patternEdgeCost (pat : List Nat) : Nat := pat.foldl (fun s t => s + t) 0
def patternVertexLen (pat : List Nat) : Nat := pat.foldl (fun s t => s + (t + 1)) 0

def patternTerms (n : Nat) (cyc : List Nat) (pat : List Nat) : Option (List (Nat × Q)) :=
  if pat == [3] then
    if cyc.length == 3 then some (tileTerms n 3 cyc) else none
  else if pat == [4] then
    if cyc.length == 4 then some (tileTerms n 4 cyc) else none
  else if !pat.all (· ≤ 2) || patternVertexLen pat != cyc.length || patternEdgeCost pat == 0 then none
  else
    let ell := cyc.length
    let summed := (List.range ell).foldl (fun acc rotIdx =>
      let v0 := cyc.drop rotIdx ++ cyc.take rotIdx
      let (_, terms) := pat.foldl (fun (st : List Nat × List (Nat × Q)) t =>
        let (rem, cur) := st
        let k := t + 1
        (rem.drop k, combinePermMap n cur (tileTerms n t (rem.take k)))) (v0, [(idPacked n, 1)])
      terms.foldl (fun a2 (p, w) =>
        let rec ins : List (Nat × Q) → List (Nat × Q)
          | [] => [(p, w)]
          | (p', w') :: rs => if p == p' then (p', w' + w) :: rs else (p', w') :: ins rs
        ins a2) acc) []
    some (summed.map fun (p, w) => (p, w / (ell : Q)))

def cycleBound (n : Nat) (cyc : List Nat) (recipe : List (List Nat)) : Option (List (Nat × Q)) :=
  match recipe with
  | [pat] =>
    if pat == [3] || pat == [4] then patternTerms n cyc pat
    else if 2 * patternEdgeCost pat ≤ cyc.length then patternTerms n cyc pat
    else none
  | [pL, pH] =>
    let cL := patternEdgeCost pL
    let cH := patternEdgeCost pH
    let ell := cyc.length
    if 2 * cL < ell && ell < 2 * cH then
      let w : Q := (q ell 2 - (cL : Q)) / ((cH - cL : Nat) : Q)
      match patternTerms n cyc pL, patternTerms n cyc pH with
      | some tL, some tH =>
        let scaledL := tL.map fun (p, v) => (p, (1 - w) * v)
        let scaledH := tH.map fun (p, v) => (p, w * v)
        let merged := scaledH.foldl (fun acc (p, v) =>
          let rec ins : List (Nat × Q) → List (Nat × Q)
            | [] => [(p, v)]
            | (p', v') :: rs => if p == p' then (p', v' + v) :: rs else (p', v') :: ins rs
          ins acc) scaledL
        some merged
      | _, _ => none
    else none
  | _ => none

def verifyRouteRowWithTrees (n gSize oSize : Nat) (gTree : BTree (Nat × Nat)) (oTree : BTree OrbitRec)
    (o : Nat) (recipes : List (List (List Nat)))
    (wits : List (Nat × Nat × Bool × Nat))
    (rowDen : Nat) (storedRow : List (Nat × Int)) : Bool :=
  if o == 0 || o ≥ oSize || rowDen == 0 then false
  else
    let cs := movedCyclesPacked n (BTree.getD (0, 0, 0, 0) 8 o oTree).1
    if cs.length != recipes.length then false
    else
      let termsOpt := (cs.zip recipes).foldl (fun accO (cyc, recp) =>
        match accO with
        | none => none
        | some acc =>
          match cycleBound n cyc recp with
          | none => none
          | some cb => some (combinePermMap n acc cb)) (some [(idPacked n, 1)])
      match termsOpt with
      | none => false
      | some terms =>
        let witBST := BST.ofSortedList (wits.map fun (pw, r) => (pw, r))
        let orbAccOpt := terms.foldl (fun accO (p, w) =>
          match accO with
          | none => none
          | some acc =>
            match BST.find? p witBST with
            | none => none
            | some (oid, isNeg, gi) =>
              if oid ≥ oSize || gi ≥ gSize then none
              else
                let rep := (BTree.getD (0, 0, 0, 0) 8 oid oTree).1
                let h := (BTree.getD (0, 0) 11 gi gTree).1
                let src := if isNeg then invPacked n rep else rep
                if conjPacked n src h != p then none
                else some (QTree.addAt 8 oid w acc)) (some (QTree.mkZero 8))
        match orbAccOpt with
        | none => false
        | some orbAcc =>
          if QTree.getAt 8 0 orbAcc != (0 : Q) then false
          else
            let tr := storedRow.foldl (fun t (c, v) => IntTree.addAt 8 c v t) (IntTree.mkZero 8)
            (List.range oSize).all fun j =>
              decide (QTree.getAt 8 j orbAcc == q (IntTree.getAt 8 j tr) rowDen)

def verifyRouteList (n : Nat) (G : Array (Nat × Nat)) (orbits : Array OrbitRec)
    (rows : Array (Nat × Option Nat × List (Nat × Int)))
    (specs : List (Nat × Nat × List (List (List Nat)) × List (Nat × Nat × Bool × Nat) × Nat)) : Bool :=
  let gList := G.toList
  let oList := orbits.toList
  let gTree := BTree.ofList 11 gList
  let oTree := BTree.ofList 8 oList
  let rTree := BTree.ofList 9 rows.toList
  specs.all fun (ri, o, recs, wits, rDen) =>
    verifyRouteRowWithTrees n gList.length oList.length gTree oTree o recs wits rDen
      (BTree.getD (1, none, []) 9 ri rTree).2.2

/-! ### Exchange (`x`) & Ordered-State (`u`) SOS spec validation and first-principles row verification -/

def isSortedUniqueSubset (n : Nat) (xs : List Nat) : Bool :=
  !xs.isEmpty && xs.all (· < n) &&
  (List.range xs.length).all fun i =>
    if i == 0 then true else xs.getD (i - 1) 0 < xs.getD i 0

def combos : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (combos xs k).map (x :: ·) ++ combos xs (k + 1)

/-- Exact lexicographic `k`-permutations matching Python `itertools.permutations(xs, k)`. -/
def kPerms : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | xs, k + 1 =>
    (List.range xs.length).flatMap fun i =>
      let x := xs.getD i 0
      let rest := xs.take i ++ xs.drop (i + 1)
      (kPerms rest k).map (x :: ·)

def enumMatchings (b c : List Nat) (k : Nat) : List (List (Nat × Nat)) :=
  (combos b k).flatMap fun xs =>
    (kPerms c k).map fun ys => xs.zip ys

def enumOrderedStates (b c : List Nat) (k : Nat) : List (List (Nat × Nat) × List Nat × List Nat) :=
  (enumMatchings b c k).flatMap fun m =>
    let lb := m.map (·.1)
    let rc := m.map (·.2)
    let u := b.filter fun x => !lb.contains x
    let v := c.filter fun x => !rc.contains x
    (permsOf u).flatMap fun left =>
      (permsOf v).map fun right => (m, left, right)

def verifyExchangeSpecValid (n : Nat) (isOrdered : Bool) (b c : List Nat) (k : Nat)
    (e f : Int) (aWord bWord : List Int) (hermitian : Bool) (divisor : Nat)
    (storedRow : List (Nat × Int)) : Bool :=
  let disjoint := b.all fun x => !c.contains x
  let kOk := 1 ≤ k && k ≤ Nat.min b.length c.length
  let efOk := if isOrdered then e == -1 && f == 0 else (e == 0 || e == 1) && (f == 0 || f == 1)
  let mMatch := choose b.length k * falling c.length k
  let mExpected :=
    if isOrdered then mMatch * factorial (b.length - k) * factorial (c.length - k)
    else mMatch
  let imagOk := hermitian || bWord.all (· == 0)
  let idZero := storedRow.all fun (coord, v) => coord != 0 || v == 0
  isSortedUniqueSubset n b && isSortedUniqueSubset n c && disjoint && kOk && efOk &&
  aWord.length == mExpected && bWord.length == mExpected && imagOk && divisor > 0 && idZero

def insertNatAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNatAsc x ys

def sortNatAsc (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertNatAsc x acc) []

def insertNatPairAsc (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertNatPairAsc x ys

def sortNatPairsAsc (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  xs.foldl (fun acc x => insertNatPairAsc x acc) []

def verifyExchangeBatchX (n realCnt dim treeDepth : Nat) (oTree : BTree OrbitRec)
    (witBST : BST (Nat × Bool)) (hermitian : Bool)
    (b c : List Nat) (k : Nat)
    (specs : List (Nat × Nat × List Int × List Int × Nat × List (Nat × Int))) : Bool :=
  let support := sortNatAsc (b ++ c)
  let matchList := enumMatchings b c k
  let m := matchList.length
  let findMatch (ml : List (Nat × Nat)) : Option Nat :=
    (matchList.zip (List.range m)).find? (fun (mm, _) => mm == ml) |>.map (·.2)
  let baseId := idPacked n
  let tbs := (combos support b.length).filter fun tb => (tb.countP fun x => c.contains x) == k
  let termsOpt : Option (List (Nat × Nat × Int × Int × Nat × Bool)) :=
    tbs.foldl (fun accO tb =>
      match accO with
      | none => none
      | some acc =>
        let tc := support.filter fun z => !tb.contains z
        let leftListOpt : Option (List (Nat × Nat × Int)) :=
          (permsOf tb).foldl (fun lO pb =>
            match lO with
            | none => none
            | some ls =>
              let mL := (b.zip pb).filter fun (_, v) => c.contains v
              match findMatch mL with
              | none => none
              | some i =>
                let s := parityList (pb.filter fun v => b.contains v)
                let pL := applyCycleList n baseId b pb
                some ((pL, i, s) :: ls)) (some [])
        match leftListOpt with
        | none => none
        | some leftList =>
          (permsOf tc).foldl (fun accO2 pc =>
            match accO2 with
            | none => none
            | some acc2 =>
              let mRraw := (c.zip pc).filterMap fun (u, v) => if b.contains v then some (v, u) else none
              let mR := sortNatPairsAsc mRraw
              match findMatch mR with
              | none => none
              | some j =>
                let t := parityList (pc.filter fun v => c.contains v)
                leftList.foldl (fun accO3 (pL, i, s) =>
                  match accO3 with
                  | none => none
                  | some acc3 =>
                    if i > j then some acc3
                    else
                      let fullP := applyCycleList n pL c pc
                      match BST.find? fullP witBST with
                      | none => none
                      | some (o, isNeg) => some ((i, j, s, t, o, isNeg) :: acc3)) (some acc2)) (some acc)) (some [])
  match termsOpt with
  | none => false
  | some terms =>
    specs.all fun (e, f, aW, bW, div, storedRow) =>
      let aTree := BTree.ofList 8 aW
      let bTree := BTree.ofList 8 bW
      let tr := terms.foldl (fun tr (i, j, s, t, o, isNeg) =>
        let u := BTree.getD 0 8 i aTree
        let v := BTree.getD 0 8 i bTree
        if u == 0 && v == 0 then tr
        else
          let sgn : Int := (if e == 1 then s else 1) * (if f == 1 then t else 1)
          if i == j then
            let coef := sgn * (u * u + v * v - u * v)
            if coef == 0 then tr else IntTree.addAt treeDepth o coef tr
          else
            let aj := BTree.getD 0 8 j aTree
            let bj := BTree.getD 0 8 j bTree
            let rCoef := sgn * ((2 * u - v) * aj + (2 * v - u) * bj)
            let tr1 := if rCoef == 0 then tr else IntTree.addAt treeDepth o rCoef tr
            if hermitian then
              let pairP1 := (BTree.getD (0, 0, 0, 0) 8 o oTree).2.2.1
              if pairP1 > 0 then
                let iCoef0 := sgn * (u * bj - v * aj)
                let iCoef := if !isNeg then -iCoef0 else iCoef0
                if iCoef == 0 then tr1
                else IntTree.addAt treeDepth (realCnt + pairP1 - 1) iCoef tr1
              else tr1
            else tr1) (IntTree.mkZero treeDepth)
      let stTr := storedRow.foldl (fun t (coord, val) => IntTree.addAt treeDepth coord val t) (IntTree.mkZero treeDepth)
      let divI : Int := (div : Int)
      (List.range dim).all fun coord =>
        IntTree.getAt treeDepth coord tr == divI * IntTree.getAt treeDepth coord stTr

def verifyExchangeBatchU (n realCnt dim treeDepth : Nat) (oTree : BTree OrbitRec)
    (witBST : BST (Nat × Bool)) (hermitian : Bool)
    (b c : List Nat) (k : Nat)
    (specs : List (List Int × List Int × Nat × List (Nat × Int))) : Bool :=
  let states := enumOrderedStates b c k
  let baseId := idPacked n
  specs.all fun (aW, bW, div, storedRow) =>
    let active : List (List (Nat × Nat) × List Nat × List Nat × Int × Int) :=
      (states.zip (aW.zip bW)).filterMap fun ((mS, uS, vS), (u, v)) =>
        if u == 0 && v == 0 then none
        else some (mS, uS, vS, u, v)
    let rec inner (p0 : Nat) (uI vI : List Nat) (u v : Int)
        : List (List (Nat × Nat) × List Nat × List Nat × Int × Int) → Option IntTree → Option IntTree
      | [], trO => trO
      | (mJ, sJ, tJ, aj, bj) :: rest, some tr =>
        let p1 := applyCycleList n p0 (mJ.map (·.2)) (mJ.map (·.1))
        let p2 := applyCycleList n p1 uI sJ
        let fullP := applyCycleList n p2 tJ vI
        match BST.find? fullP witBST with
        | none => none
        | some (o, isNeg) =>
          let rCoef := (2 * u - v) * aj + (2 * v - u) * bj
          let tr1 := if rCoef == 0 then tr else IntTree.addAt treeDepth o rCoef tr
          let tr2 :=
            if hermitian then
              let pairP1 := (BTree.getD (0, 0, 0, 0) 8 o oTree).2.2.1
              if pairP1 > 0 then
                let iCoef0 := u * bj - v * aj
                let iCoef := if !isNeg then -iCoef0 else iCoef0
                if iCoef == 0 then tr1 else IntTree.addAt treeDepth (realCnt + pairP1 - 1) iCoef tr1
              else tr1
            else tr1
          inner p0 uI vI u v rest (some tr2)
      | _, none => none
    let rec outer : List (List (Nat × Nat) × List Nat × List Nat × Int × Int) → Option IntTree → Option IntTree
      | [], trO => trO
      | (mI, uI, vI, u, v) :: rest, some tr =>
        let p0 := applyCycleList n baseId (mI.map (·.1)) (mI.map (·.2))
        let p1 := applyCycleList n p0 (mI.map (·.2)) (mI.map (·.1))
        let p2 := applyCycleList n p1 uI uI
        let fullP := applyCycleList n p2 vI vI
        match BST.find? fullP witBST with
        | none => none
        | some (o, _) =>
          let diagCoef := u * u + v * v - u * v
          let tr1 := if diagCoef == 0 then tr else IntTree.addAt treeDepth o diagCoef tr
          outer rest (inner p0 uI vI u v rest (some tr1))
      | _, none => none
    match outer active (some (IntTree.mkZero treeDepth)) with
    | none => false
    | some tr =>
      let stTr := storedRow.foldl (fun t (coord, val) => IntTree.addAt treeDepth coord val t) (IntTree.mkZero treeDepth)
      let divI : Int := (div : Int)
      (List.range dim).all fun coord =>
        IntTree.getAt treeDepth coord tr == divI * IntTree.getAt treeDepth coord stTr

/-! ### Exact independent sparse `Z[omega]` Gram matrix verification -/

def buildSparseGram (n : Nat) (cyc : List Nat) : List (List QuadElem) :=
  let deg := cyc.length
  let vecs : List (List QuadElem) := (List.range n).map fun i =>
    let priv := (List.range n).map fun j => if i == j then ((1 : Int), (0 : Int)) else ((0 : Int), (0 : Int))
    priv ++ List.replicate deg ((0 : Int), (0 : Int))
  let vecs2 := (List.range deg).foldl (fun vs k =>
    let i := cyc.getD k 0
    let j := cyc.getD ((k + 1) % deg) 0
    let w : QuadElem := if k == 0 then (0, 2) else ((1 + k % 2 : Int), 0)
    let vs1 := vs.set i ((vs.getD i []).set (n + k) (1, 0))
    vs1.set j ((vs1.getD j []).set (n + k) w)) vecs
  (List.range n).map fun i =>
    let ui := vecs2.getD i []
    (List.range n).map fun j =>
      let wj := vecs2.getD j []
      (List.range (n + deg)).foldl (fun acc t =>
        qadd acc (zmul (zstar (ui.getD t (0, 0))) (wj.getD t (0, 0)))) (0, 0)

def supportedMonomials (n : Nat) (mat : List (List QuadElem)) : List (Nat × QuadElem) :=
  let rec go : Nat → Nat → Nat → Nat → QuadElem → List (Nat × QuadElem)
    | 0, _, _, curP, z => [(curP, z)]
    | fuel + 1, row, usedMask, curP, z =>
      let rArr := mat.getD row []
      (List.range n).flatMap fun j =>
        if (usedMask >>> j) % 2 == 1 then []
        else
          let e := rArr.getD j (0, 0)
          if e == (0, 0) then []
          else go fuel (row + 1) (usedMask ||| (1 <<< j)) ((curP <<< 4) + j) (zmul z e)
  go n 0 0 0 (1, 0)

def verifySparseGramAndRows (n : Nat) (G : Array (Nat × Nat)) (orbits : Array OrbitRec)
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
  if !diagOk || (mons.length : Int) != expectedMons || idZ != (expectedDiag, 0) ||
     permZ != (expectedPerm, 0) || expectedPerm ≤ expectedDiag then false
  else
    let gList := G.toList
    let gSize := gList.length
    let gTree := BTree.ofList 11 gList
    let orbList := orbits.toList
    let realCnt := orbList.length
    let oTree := BTree.ofList 8 orbList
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

end LiebP2.PermGroupCore
