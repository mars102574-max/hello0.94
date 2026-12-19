import Direct300.Schedule

namespace Direct300.S5893

def slice : Slice := ⟨20613587838, 20616926786, 68604968183, 68616612132, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208685 := by decide +kernel

def plan : Schedule 20613587838 20616926786 68604968183 68616612132 :=
  .leaf slice bounds.1

end Direct300.S5893
