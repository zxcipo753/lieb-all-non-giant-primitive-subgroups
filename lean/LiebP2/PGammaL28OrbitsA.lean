module
public import LiebP2.PGammaL28Chars

@[expose] public section
namespace LiebP2.PGammaL28

open AlgebraCore PermGroupCore

theorem pg_orbits_s00_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 0 6 = true := by decide +kernel
theorem pg_orbits_s01_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 6 6 = true := by decide +kernel
theorem pg_orbits_s02_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 12 13 = true := by decide +kernel
theorem pg_orbits_s03_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 25 12 = true := by decide +kernel
theorem pg_orbits_s04_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 37 12 = true := by decide +kernel
theorem pg_orbits_s05_ok : verifyOrbitRange9P9 pgGroupP9 pgShapes pgOrbits 49 12 = true := by decide +kernel

end LiebP2.PGammaL28
