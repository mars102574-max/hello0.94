import Direct300.Schedule

namespace Direct300.S0138

def slice : Slice := ⟨578559681, 582550047, 1596510150, 1608158663, 11648513⟩

theorem bounds : slice.Valid ∧ slice.pages = 249398 := by decide +kernel

def plan : Schedule 578559681 582550047 1596510150 1608158663 :=
  .leaf slice bounds.1

end Direct300.S0138
