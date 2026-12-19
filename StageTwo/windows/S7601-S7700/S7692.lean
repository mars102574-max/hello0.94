import Direct300.Schedule

namespace Direct300.S7692

def slice : Slice := ⟨26584253031, 26587553665, 89552433162, 89564077112, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206290 := by decide +kernel

def plan : Schedule 26584253031 26587553665 89552433162 89564077112 :=
  .leaf slice bounds.1

end Direct300.S7692
