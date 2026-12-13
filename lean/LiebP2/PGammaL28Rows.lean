module
public import LiebP2.PGammaL28RowsA

@[expose] public section
namespace LiebP2.PGammaL28

open AlgebraCore PermGroupCore GroupFast

theorem pg_hd_route_c0_ok : verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree pgHdRouteSpecs_c0 = true := by decide +kernel
theorem pg_hd_route_c1_ok : verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree pgHdRouteSpecs_c1 = true := by decide +kernel
theorem pg_hd_route_c2_ok : verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree pgHdRouteSpecs_c2 = true := by decide +kernel
theorem pg_hd_route_c3a_ok : verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree (pgHdRouteSpecs_c3.take 3) = true := by decide +kernel
theorem pg_hd_route_c3b_ok : verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree (pgHdRouteSpecs_c3.drop 3) = true := by decide +kernel
theorem pg_hd_route_c4a_ok : verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree (pgHdRouteSpecs_c4.take 3) = true := by decide +kernel
theorem pg_hd_route_c4b_ok : verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree (pgHdRouteSpecs_c4.drop 3) = true := by decide +kernel
theorem pg_hd_route_c5_ok : verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree pgHdRouteSpecs_c5 = true := by decide +kernel

theorem pg_hd_route_ok : verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree pgHdRouteSpecs = true := by
  let chk : (Nat × Nat × List (List (List Nat)) × List (Nat × Nat × Bool × Nat) × Nat) → Bool :=
    fun (ri, o, recs, wits, rDen) =>
      verifyRouteRowWithTrees 9 1512 201 pgGroupTree pgOrbitsTree o recs wits rDen
        (BTree.getD (1, none, []) 9 ri pgHdRowsTree).2.2
  have hc3 : pgHdRouteSpecs_c3.all chk = true :=
    pg_all_of_take_drop chk 3 pgHdRouteSpecs_c3 pg_hd_route_c3a_ok pg_hd_route_c3b_ok
  have hc4 : pgHdRouteSpecs_c4.all chk = true :=
    pg_all_of_take_drop chk 3 pgHdRouteSpecs_c4 pg_hd_route_c4a_ok pg_hd_route_c4b_ok
  have hc0 : pgHdRouteSpecs_c0.all chk = true := pg_hd_route_c0_ok
  have hc1 : pgHdRouteSpecs_c1.all chk = true := pg_hd_route_c1_ok
  have hc2 : pgHdRouteSpecs_c2.all chk = true := pg_hd_route_c2_ok
  have hc5 : pgHdRouteSpecs_c5.all chk = true := pg_hd_route_c5_ok
  change pgHdRouteSpecs.all chk = true
  simp [pgHdRouteSpecs, hc0, hc1, hc2, hc3, hc4, hc5]

theorem pg_hd_gram_ok :
    verifySparseGramAndRowsFast 9 1512 pgGroupTree pgOrbits pgOrbitsTree pgGramCyc pgGramStats.1 pgGramStats.2.1 pgGramStats.2.2 pgGramMonWits false pgHdRows = true := by
  decide +kernel

theorem pg_highdeg_route_26_and_gram_ok :
    verifyRouteListFast 9 1512 201 pgGroupTree pgOrbitsTree pgHdRowsTree pgHdRouteSpecs = true ∧
    verifySparseGramAndRowsFast 9 1512 pgGroupTree pgOrbits pgOrbitsTree pgGramCyc pgGramStats.1 pgGramStats.2.1 pgGramStats.2.2 pgGramMonWits false pgHdRows = true :=
  ⟨pg_hd_route_ok, pg_hd_gram_ok⟩

end LiebP2.PGammaL28
