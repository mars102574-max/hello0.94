import Direct300.Schedule

namespace Direct300.S7755

def slice : Slice := ⟨26792156969, 26795456443, 90286001976, 90297645925, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206218 := by decide +kernel

def plan : Schedule 26792156969 26795456443 90286001976 90297645925 :=
  .leaf slice bounds.1

end Direct300.S7755
