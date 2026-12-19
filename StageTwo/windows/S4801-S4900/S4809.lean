import Direct300.Schedule

namespace Direct300.S4809

def slice : Slice := ⟨16978583110, 16981951882, 55982927026, 55994570977, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210549 := by decide +kernel

def plan : Schedule 16978583110 16981951882 55982927026 55994570977 :=
  .leaf slice bounds.1

end Direct300.S4809
