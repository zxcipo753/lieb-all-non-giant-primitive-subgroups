module
public import LiebP2.SpecGate

@[expose] public section
namespace LiebP2.Audit

open AlgebraCore SpecGate

/-! Definitional `rfl` boundary locks equating every top-level proposition and key parameter
table to its explicit expansion, followed by the bundled proof `verified_bundle` and explicit
assumption-check commands. -/

theorem algebra_core_spec_rfl :
    AlgebraCore.AlgebraCoreStatement =
      (AlgebraCore.P3PathAlgebra ∧
       AlgebraCore.EisensteinHermitianAlgebra ∧
       AlgebraCore.RadicalBoundsStatement ∧
       AlgebraCore.SpectralInversesStatement) := rfl

theorem small_deg_spec_rfl :
    SmallDeg.SmallDegStatement =
      ((SmallDeg.verifyPGL211 = true) ∧
       (SmallDeg.verifyPGammaL29MatchingBasis = true) ∧
       (SmallDeg.verifyPSL28Certificate = true) ∧
       (SmallDeg.verifyPGL27Core = true) ∧
       (SmallDeg.verifyCapacityCoreBounds = true) ∧
       (SmallDeg.verifyAllCharLedger34 = true)) := rfl

theorem m12_spec_rfl :
    M12.M12Statement =
      ((M12.m12VerifyEndRanges = true) ∧
       (M12.m12VerifyCombinatoricsAndRep = true) ∧
       (M12.verifyFactorSlice 0 61 = true ∧ M12.verifyFactorSlice 61 60 = true ∧ M12.verifyFactorSlice 121 60 = true) ∧
       (M12.verifyAtomRowSlice 0 95 = true ∧ M12.verifyAtomRowSlice 95 95 = true ∧ M12.verifyAtomRowSlice 190 95 = true ∧
        M12.verifyAtomRowSlice 285 95 = true ∧ M12.verifyAtomRowSlice 380 89 = true) ∧
       (M12.m12VerifyContiguousCover = true ∧
        M12.m12CheckCellRangeDC 0 5 = true ∧ M12.m12CheckCellRangeDC 5 5 = true ∧
        M12.m12CheckCellRangeDC 10 5 = true ∧ M12.m12CheckCellRangeDC 15 5 = true ∧
        M12.m12CheckCellRangeDC 20 5 = true)) := rfl

theorem bundle_spec_rfl :
    MainCertificateStatement =
      (AlgebraCore.AlgebraCoreStatement ∧
       Deg6.Deg6Statement ∧
       ASL32.ASL32Statement ∧
       PGammaL28.PGammaL28Statement ∧
       M12.M12Statement ∧
       CensusT3.CensusT3Statement ∧
       SmallDeg.SmallDegStatement) := rfl

-- Parameter-table definitional locks
theorem pgammal28_cubic_params_spec_rfl :
    (PGammaL28.pgCuBasis0_charIds, PGammaL28.pgCuBasis0_slope) = ([1, 2], (7, 8)) := rfl

theorem pgammal28_principal_slope_spec_rfl :
    PGammaL28.pgHdBasis0_slope = (3, 4) := rfl

theorem asl32_principal_slope_spec_rfl :
    ASL32.aslBasis0_slope = (7, 8) := rfl

theorem psl25_amd_slope_spec_rfl :
    Deg6.pslBasis0_slope = (19, 20) := rfl

theorem pgl25_signed_slopes_spec_rfl :
    (Deg6.pglBasis0_slope, Deg6.pglBasis1_slope) = ((7, 8), (7, 8)) := rfl

theorem m12_params_spec_rfl :
    (M12.m12Scale, M12.m12D, M12.m12NumOrbits, M12.m12NumClasses, M12.m12NumVars) =
    (10000000000000, 76, 384, 14, 474) := rfl

theorem pgl211_frame_nums_spec_rfl :
    SmallDeg.pgl211FrameNums = [500, 422, 369, 331, 301, 276, 256, 240, 225, 213, 202] := rfl

theorem verified_bundle : MainCertificateStatement :=
  ⟨AlgebraCore.algebra_core_verified,
   Deg6.deg6_verified,
   ASL32.asl32_verified,
   PGammaL28.pgammal28_verified,
   M12.m12_verified,
   CensusT3.census_t3_verified,
   SmallDeg.small_deg_verified⟩

end LiebP2.Audit

#print axioms LiebP2.AlgebraCore.p3_path_algebra_ok
#print axioms LiebP2.AlgebraCore.eisenstein_hermitian_algebra_ok
#print axioms LiebP2.AlgebraCore.radical_bounds_ok
#print axioms LiebP2.AlgebraCore.spectral_inverses_ok
#print axioms LiebP2.AlgebraCore.algebra_core_verified
#print axioms LiebP2.Deg6.pgl_group_ok
#print axioms LiebP2.Deg6.pgl_chars_and_orbits_ok
#print axioms LiebP2.Deg6.pgl_all_57_rows_provenance_ok
#print axioms LiebP2.Deg6.pgl_all_7_irreps_ok
#print axioms LiebP2.Deg6.psl_group_ok
#print axioms LiebP2.Deg6.psl_chars_and_orbits_ok
#print axioms LiebP2.Deg6.psl_all_47_rows_provenance_ok
#print axioms LiebP2.Deg6.psl_all_5_irreps_and_amd_19_20_ok
#print axioms LiebP2.Deg6.deg6_verified
#print axioms LiebP2.ASL32.asl_group_ok
#print axioms LiebP2.ASL32.asl_chars_and_hist_ok
#print axioms LiebP2.ASL32.asl_orbits_totals_ok
#print axioms LiebP2.ASL32.asl_central_and_inv_ok
#print axioms LiebP2.ASL32.asl_route_25_ok
#print axioms LiebP2.ASL32.asl_exchange_specs_and_gram_ok
#print axioms LiebP2.ASL32.asl_compact_exchange_ok
#print axioms LiebP2.ASL32.asl_bases_0_to_4_ok
#print axioms LiebP2.ASL32.asl_bases_5_to_9_ok
#print axioms LiebP2.ASL32.asl32_verified
#print axioms LiebP2.PGammaL28.pg_group_ok
#print axioms LiebP2.PGammaL28.pg_chars_ok
#print axioms LiebP2.PGammaL28.pg_orbits_totals_ok
#print axioms LiebP2.PGammaL28.pg_cubic_central_and_specs_ok
#print axioms LiebP2.PGammaL28.pg_cubic_compact_splits_and_gram_ok
#print axioms LiebP2.PGammaL28.pg_highdeg_central_inv_specs_ok
#print axioms LiebP2.PGammaL28.pg_highdeg_route_26_and_gram_ok
#print axioms LiebP2.PGammaL28.pg_cubic_eisenstein_282_sos_ok
#print axioms LiebP2.PGammaL28.pg_principal_200_ok
#print axioms LiebP2.PGammaL28.pg_highdeg_abs_4_profiles_ok
#print axioms LiebP2.PGammaL28.pgammal28_verified
#print axioms LiebP2.M12.m12_end_ranges_ok
#print axioms LiebP2.M12.m12_combinatorics_and_rep_ok
#print axioms LiebP2.M12.m12_cells_0_to_4_ok
#print axioms LiebP2.M12.m12_cells_5_to_9_ok
#print axioms LiebP2.M12.m12_cells_10_to_14_ok
#print axioms LiebP2.M12.m12_cells_15_to_19_ok
#print axioms LiebP2.M12.m12_cells_20_to_24_ok
#print axioms LiebP2.M12.m12_contiguous_cover_ok
#print axioms LiebP2.M12.m12_verified
#print axioms LiebP2.CensusT3.beta_certs_ok
#print axioms LiebP2.CensusT3.mid36_all_36_ok
#print axioms LiebP2.CensusT3.ambient_grid_and_mat_ok
#print axioms LiebP2.CensusT3.grid_upper_12_to_18_ok
#print axioms LiebP2.CensusT3.ge33_order_and_moment_ok
#print axioms LiebP2.CensusT3.ge33_subsets_and_products_ok
#print axioms LiebP2.CensusT3.ge33_remaining_116_ok
#print axioms LiebP2.CensusT3.census_1_to_32_reconciliation_ok
#print axioms LiebP2.CensusT3.census_t3_verified
#print axioms LiebP2.SmallDeg.pgl211_and_obstructions_ok
#print axioms LiebP2.SmallDeg.pgammal29_41_atom_matching_basis_ok
#print axioms LiebP2.SmallDeg.psl28_27_cut_cert_ok
#print axioms LiebP2.SmallDeg.pgl27_59_cut_core_ok
#print axioms LiebP2.SmallDeg.capacity_p14_3_and_p16_3_ok
#print axioms LiebP2.SmallDeg.all_char_ledger_34_ok
#print axioms LiebP2.SmallDeg.small_deg_verified
#print axioms LiebP2.Audit.algebra_core_spec_rfl
#print axioms LiebP2.Audit.small_deg_spec_rfl
#print axioms LiebP2.Audit.m12_spec_rfl
#print axioms LiebP2.Audit.bundle_spec_rfl
#print axioms LiebP2.Audit.pgammal28_cubic_params_spec_rfl
#print axioms LiebP2.Audit.pgammal28_principal_slope_spec_rfl
#print axioms LiebP2.Audit.asl32_principal_slope_spec_rfl
#print axioms LiebP2.Audit.psl25_amd_slope_spec_rfl
#print axioms LiebP2.Audit.pgl25_signed_slopes_spec_rfl
#print axioms LiebP2.Audit.m12_params_spec_rfl
#print axioms LiebP2.Audit.pgl211_frame_nums_spec_rfl
#print axioms LiebP2.Audit.verified_bundle
