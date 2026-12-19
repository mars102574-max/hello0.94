import Direct300.Schedule

namespace Direct300.S5523

def slice : Slice := ⟨19376443284, 19379791689, 64296706902, 64308350851, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209276 := by decide +kernel

def plan : Schedule 19376443284 19379791689 64296706902 64308350851 :=
  .leaf slice bounds.1

end Direct300.S5523
