module
public import LiebP2.PGammaL28Chars

@[expose] public section
namespace LiebP2.PGammaL28

open AlgebraCore PermGroupCore

theorem pg_orbits_s11_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 131 14 = true := by decide +kernel
theorem pg_orbits_s12_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 145 14 = true := by decide +kernel
theorem pg_orbits_s13_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 159 14 = true := by decide +kernel
theorem pg_orbits_s14_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 173 14 = true := by decide +kernel
theorem pg_orbits_s15_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 187 14 = true := by decide +kernel

theorem pg_orbits_totals_ok :
    verifyOrbitTotals 9 201 82 pgShapes pgOrbits = true := by
  decide +kernel

end LiebP2.PGammaL28
