module
public import LiebP2.M12Cells0
public import LiebP2.M12Cells1
public import LiebP2.M12Cells2

@[expose] public section
namespace LiebP2.M12

theorem m12_cell_15_ok : m12CheckCellDC 15 = true := by decide +kernel
theorem m12_cell_16_ok : m12CheckCellDC 16 = true := by decide +kernel
theorem m12_cell_17_ok : m12CheckCellDC 17 = true := by decide +kernel
theorem m12_cell_18_ok : m12CheckCellDC 18 = true := by decide +kernel
theorem m12_cell_19_ok : m12CheckCellDC 19 = true := by decide +kernel
theorem m12_cells_15_to_19_ok : m12CheckCellRangeDC 15 5 = true := by
  simp [m12CheckCellRangeDC, List.range', List.all, m12_cell_15_ok, m12_cell_16_ok, m12_cell_17_ok, m12_cell_18_ok, m12_cell_19_ok]

end LiebP2.M12
