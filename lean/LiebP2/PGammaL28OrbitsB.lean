module
public import LiebP2.PGammaL28Chars

@[expose] public section
namespace LiebP2.PGammaL28

open AlgebraCore PermGroupCore

theorem pg_orbits_s06_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 61 14 = true := by decide +kernel
theorem pg_orbits_s07_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 75 14 = true := by decide +kernel
theorem pg_orbits_s08_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 89 14 = true := by decide +kernel
theorem pg_orbits_s09_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 103 14 = true := by decide +kernel
theorem pg_orbits_s10_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 117 14 = true := by decide +kernel

end LiebP2.PGammaL28
