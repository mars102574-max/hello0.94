import Direct300.Schedule

namespace Direct300.S7110

def slice : Slice := ⟨24660058367, 24663370226, 82775654611, 82787298560, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206992 := by decide +kernel

def plan : Schedule 24660058367 24663370226 82775654611 82787298560 :=
  .leaf slice bounds.1

end Direct300.S7110
