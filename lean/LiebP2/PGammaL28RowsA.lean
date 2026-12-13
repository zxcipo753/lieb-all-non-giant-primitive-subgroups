module
public import LiebP2.PGammaL28CubicRows

@[expose] public section
namespace LiebP2.PGammaL28

open AlgebraCore PermGroupCore GroupFast

def pgHdRowsTree : BTree (Nat × Option Nat × List (Nat × Int)) := BTree.ofList 9 pgHdRows.toList

theorem pg_all_of_take_drop {α : Type} (p : α → Bool) (k : Nat) (xs : List α)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) : xs.all p = true := by
  rw [← List.take_append_drop k xs, List.all_append, h1, h2]; rfl

def pgHdCheckOneCentral (t : Nat × List CentralAtom × Nat × Nat) : Bool :=
  verifyCentralRow 9 pgShapes pgOrbits t.2.1 t.2.2.1 t.2.2.2 (BTree.getD (1, none, []) 9 t.1 pgHdRowsTree).2.2

def pgHdVerifyInvEx : Bool :=
  (pgHdInvSpecs.all fun (ri, o) =>
    verifyInvolutionRow 9 pgOrbits o (BTree.getD (1, none, []) 9 ri pgHdRowsTree).2.2) &&
  (pgHdExchangeSpecs.all fun (ri, isOrd, b, c, k, e, f, aw, bw, div) =>
    verifyExchangeSpecValid 9 isOrd b c k e f aw bw false div (BTree.getD (1, none, []) 9 ri pgHdRowsTree).2.2)

def pgHdVerifyCentralInvSpecs : Bool :=
  pgHdCentralSpecs.all pgHdCheckOneCentral && pgHdVerifyInvEx

theorem pg_hd_c0a_ok : (pgHdCentralSpecs_c0.take 13).all pgHdCheckOneCentral = true := by decide +kernel
theorem pg_hd_c0b_ok : (pgHdCentralSpecs_c0.drop 13).all pgHdCheckOneCentral = true := by decide +kernel
theorem pg_hd_c1a_ok : (pgHdCentralSpecs_c1.take 13).all pgHdCheckOneCentral = true := by decide +kernel
theorem pg_hd_c1b_ok : (pgHdCentralSpecs_c1.drop 13).all pgHdCheckOneCentral = true := by decide +kernel
theorem pg_hd_c2_ok  : pgHdCentralSpecs_c2.all pgHdCheckOneCentral = true := by decide +kernel

theorem pg_hd_central_ok : pgHdCentralSpecs.all pgHdCheckOneCentral = true := by
  have h0 : pgHdCentralSpecs_c0.all pgHdCheckOneCentral = true :=
    pg_all_of_take_drop pgHdCheckOneCentral 13 pgHdCentralSpecs_c0 pg_hd_c0a_ok pg_hd_c0b_ok
  have h1 : pgHdCentralSpecs_c1.all pgHdCheckOneCentral = true :=
    pg_all_of_take_drop pgHdCheckOneCentral 13 pgHdCentralSpecs_c1 pg_hd_c1a_ok pg_hd_c1b_ok
  simp [pgHdCentralSpecs, h0, h1, pg_hd_c2_ok]

theorem pg_hd_meta_inv_ex_ok :
    pgHdRows.size = 298 ∧
    pgHdCentralSpecs.length = 63 ∧
    pgHdInvSpecs.length = 4 ∧
    pgHdRouteSpecs.length = 26 ∧
    pgHdExchangeSpecs.length = 205 ∧
    pgHdVerifyInvEx = true := by
  decide +kernel

theorem pg_highdeg_central_inv_specs_ok :
    pgHdRows.size = 298 ∧
    pgHdCentralSpecs.length = 63 ∧
    pgHdInvSpecs.length = 4 ∧
    pgHdRouteSpecs.length = 26 ∧
    pgHdExchangeSpecs.length = 205 ∧
    pgHdVerifyCentralInvSpecs = true :=
  ⟨pg_hd_meta_inv_ex_ok.1, pg_hd_meta_inv_ex_ok.2.1, pg_hd_meta_inv_ex_ok.2.2.1,
   pg_hd_meta_inv_ex_ok.2.2.2.1, pg_hd_meta_inv_ex_ok.2.2.2.2.1,
   by simp [pgHdVerifyCentralInvSpecs, pg_hd_central_ok, pg_hd_meta_inv_ex_ok.2.2.2.2.2]⟩

end LiebP2.PGammaL28
