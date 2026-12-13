module
public import LiebP2.M12CellsA

@[expose] public section
namespace LiebP2.M12

theorem m12_cell_20_ok : m12CheckCellDC 20 = true := by decide +kernel
theorem m12_cell_21_ok : m12CheckCellDC 21 = true := by decide +kernel
theorem m12_cell_22_ok : m12CheckCellDC 22 = true := by decide +kernel
theorem m12_cell_23_ok : m12CheckCellDC 23 = true := by decide +kernel
theorem m12_cell_24_ok : m12CheckCellDC 24 = true := by decide +kernel
theorem m12_cells_20_to_24_ok : m12CheckCellRangeDC 20 5 = true := by
  simp [m12CheckCellRangeDC, List.range', List.all, m12_cell_20_ok, m12_cell_21_ok, m12_cell_22_ok, m12_cell_23_ok, m12_cell_24_ok]
theorem m12_contiguous_cover_ok : m12VerifyContiguousCover = true := by decide +kernel

def M12Statement : Prop :=
  (m12VerifyEndRanges = true) ∧
  (m12VerifyCombinatoricsAndRep = true) ∧
  (verifyFactorSlice 0 61 = true ∧ verifyFactorSlice 61 60 = true ∧ verifyFactorSlice 121 60 = true) ∧
  (verifyAtomRowSlice 0 95 = true ∧ verifyAtomRowSlice 95 95 = true ∧ verifyAtomRowSlice 190 95 = true ∧
   verifyAtomRowSlice 285 95 = true ∧ verifyAtomRowSlice 380 89 = true) ∧
  (m12VerifyContiguousCover = true ∧
   m12CheckCellRangeDC 0 5 = true ∧ m12CheckCellRangeDC 5 5 = true ∧
   m12CheckCellRangeDC 10 5 = true ∧ m12CheckCellRangeDC 15 5 = true ∧
   m12CheckCellRangeDC 20 5 = true)

theorem m12_verified : M12Statement :=
  ⟨m12_end_ranges_ok, m12_combinatorics_and_rep_ok,
   ⟨m12_factors_s0_ok, m12_factors_s1_ok, m12_factors_s2_ok⟩,
   ⟨m12_atoms_s0_ok, m12_atoms_s1_ok, m12_atoms_s2_ok, m12_atoms_s3_ok, m12_atoms_s4_ok⟩,
   ⟨m12_contiguous_cover_ok, m12_cells_0_to_4_ok, m12_cells_5_to_9_ok,
    m12_cells_10_to_14_ok, m12_cells_15_to_19_ok, m12_cells_20_to_24_ok⟩⟩

end LiebP2.M12
