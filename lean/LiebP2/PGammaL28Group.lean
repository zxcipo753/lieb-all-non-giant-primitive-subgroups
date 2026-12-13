module
public import LiebP2.PGammaL28Data
public import LiebP2.GroupFast

@[expose] public section
namespace LiebP2.PGammaL28

open AlgebraCore PermGroupCore GroupFast

def pgGroupTree : BTree (Nat × Nat) := buildGroupTree pgGroupLit
def pgGroupBST : BST (Nat × Nat) := buildGroupBST pgGroupLit
def pgPToClsBST : BST Nat := buildClassBST pgGroupLit pgClassIdOfG
def pgOrbitsTree : BTree OrbitRec := buildOrbitsTree pgOrbits

theorem pg_build_ok : buildPGammaL28 = pgGroupLit := array_eq_of_toList_eq (by decide +kernel)
theorem pg_law_hdr_ok : verifyGroupLawHeader 9 1512 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs false = true := by decide +kernel
theorem pg_law_c0_ok : verifyGroupClosedSlice 9 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs 0 504 = true := by decide +kernel
theorem pg_law_c1_ok : verifyGroupClosedSlice 9 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs 504 504 = true := by decide +kernel
theorem pg_law_c2_ok : verifyGroupClosedSlice 9 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs 1008 504 = true := by decide +kernel
theorem pg_dt_ok : verifyDoubleTransitive 9 pgGroupLit = true := by decide +kernel
theorem pg_p9_ok : (pgGroupLit.toList.map fun (h, _) => (P9.ofPacked h, P9.ofPacked (invPacked9 h))).toArray = pgGroupP9 :=
  array_eq_of_toList_eq (by decide +kernel)

theorem pg_group_ok :
    buildPGammaL28 = pgGroupLit ∧
    verifyGroupLawHeader 9 1512 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs false = true ∧
    verifyGroupClosedSlice 9 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs 0 504 = true ∧
    verifyGroupClosedSlice 9 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs 504 504 = true ∧
    verifyGroupClosedSlice 9 3 pgGroupLit pgGroupTree pgGroupBST pgGenIdxs 1008 504 = true ∧
    verifyDoubleTransitive 9 pgGroupLit = true ∧
    (pgGroupLit.toList.map fun (h, _) => (P9.ofPacked h, P9.ofPacked (invPacked9 h))).toArray = pgGroupP9 :=
  ⟨pg_build_ok, pg_law_hdr_ok, pg_law_c0_ok, pg_law_c1_ok, pg_law_c2_ok, pg_dt_ok, pg_p9_ok⟩

end LiebP2.PGammaL28
