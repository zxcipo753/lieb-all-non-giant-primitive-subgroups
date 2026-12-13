module
public import LiebP2.M12Cells0

@[expose] public section
namespace LiebP2.M12

theorem m12_cell_10_ok : m12CheckCellDC 10 = true := by decide +kernel
theorem m12_cell_11_ok : m12CheckCellDC 11 = true := by decide +kernel
theorem m12_cell_12_ok : m12CheckCellDC 12 = true := by decide +kernel
theorem m12_cell_13_ok : m12CheckCellDC 13 = true := by decide +kernel
theorem m12_cell_14_ok : m12CheckCellDC 14 = true := by decide +kernel
theorem m12_cells_10_to_14_ok : m12CheckCellRangeDC 10 5 = true := by
  simp [m12CheckCellRangeDC, List.range', List.all, m12_cell_10_ok, m12_cell_11_ok, m12_cell_12_ok, m12_cell_13_ok, m12_cell_14_ok]

end LiebP2.M12
