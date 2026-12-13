module
public import LiebP2.ASL32Chars

@[expose] public section
namespace LiebP2.ASL32

open AlgebraCore PermGroupCore GroupFast

theorem asl_orbits_totals_ok : verifyOrbitTotals 8 64 4 aslShapes aslOrbits = true := by
  decide +kernel

theorem asl_orbits_s0a_ok : verifyOrbitRange8P8 aslGroupP8 aslShapes aslOrbits 0 8 = true := by decide +kernel
theorem asl_orbits_s0b_ok : verifyOrbitRange8P8 aslGroupP8 aslShapes aslOrbits 8 8 = true := by decide +kernel
theorem asl_orbits_s1_ok : verifyOrbitRange8P8 aslGroupP8 aslShapes aslOrbits 16 16 = true := by decide +kernel
theorem asl_orbits_s2_ok : verifyOrbitRange8P8 aslGroupP8 aslShapes aslOrbits 32 16 = true := by decide +kernel
theorem asl_orbits_s3_ok : verifyOrbitRange8P8 aslGroupP8 aslShapes aslOrbits 48 16 = true := by decide +kernel

end LiebP2.ASL32
