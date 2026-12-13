module
public import LiebP2.M12Cells0

@[expose] public section
namespace LiebP2.M12

theorem m12_cell_5_ok : m12CheckCellDC 5 = true := by decide +kernel
theorem m12_cell_6_ok : m12CheckCellDC 6 = true := by decide +kernel
theorem m12_cell_7_ok : m12CheckCellDC 7 = true := by decide +kernel
theorem m12_cell_8_ok : m12CheckCellDC 8 = true := by decide +kernel
theorem m12_cell_9_ok : m12CheckCellDC 9 = true := by decide +kernel
theorem m12_cells_5_to_9_ok : m12CheckCellRangeDC 5 5 = true := by
  simp [m12CheckCellRangeDC, List.range', List.all, m12_cell_5_ok, m12_cell_6_ok, m12_cell_7_ok, m12_cell_8_ok, m12_cell_9_ok]

end LiebP2.M12
