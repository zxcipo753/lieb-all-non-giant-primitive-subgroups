module
public import LiebP2.ASL32Data
public import LiebP2.GroupFast

@[expose] public section
namespace LiebP2.ASL32

open AlgebraCore PermGroupCore GroupFast

def aslGroupTree : BTree (Nat × Nat) := buildGroupTree aslGroupLit
def aslGroupBST : BST (Nat × Nat) := buildGroupBST aslGroupLit
def aslPToClsBST : BST Nat := buildClassBST aslGroupLit aslClassIdOfG
def aslOrbitsTree : BTree OrbitRec := buildOrbitsTree aslOrbits

theorem asl_build_ok : buildASL32 = aslGroupLit := array_eq_of_toList_eq (by decide +kernel)
theorem asl_law_hdr_ok : verifyGroupLawHeader 8 1344 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs false = true := by decide +kernel
theorem asl_law_c0_ok : verifyGroupClosedSlice 8 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs 0 448 = true := by decide +kernel
theorem asl_law_c1_ok : verifyGroupClosedSlice 8 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs 448 448 = true := by decide +kernel
theorem asl_law_c2_ok : verifyGroupClosedSlice 8 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs 896 448 = true := by decide +kernel
theorem asl_dt_ok : verifyDoubleTransitive 8 aslGroupLit = true := by decide +kernel
theorem asl_p8_ok : (aslGroupLit.toList.map fun (h, _) => (P8.ofPacked h, P8.ofPacked (invPacked8 h))).toArray = aslGroupP8 :=
  array_eq_of_toList_eq (by decide +kernel)

theorem asl_group_ok :
    buildASL32 = aslGroupLit ∧
    verifyGroupLawHeader 8 1344 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs false = true ∧
    verifyGroupClosedSlice 8 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs 0 448 = true ∧
    verifyGroupClosedSlice 8 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs 448 448 = true ∧
    verifyGroupClosedSlice 8 1 aslGroupLit aslGroupTree aslGroupBST aslGenIdxs 896 448 = true ∧
    verifyDoubleTransitive 8 aslGroupLit = true ∧
    (aslGroupLit.toList.map fun (h, _) => (P8.ofPacked h, P8.ofPacked (invPacked8 h))).toArray = aslGroupP8 :=
  ⟨asl_build_ok, asl_law_hdr_ok, asl_law_c0_ok, asl_law_c1_ok, asl_law_c2_ok, asl_dt_ok, asl_p8_ok⟩

end LiebP2.ASL32
