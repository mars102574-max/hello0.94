import Direct300.Schedule

namespace Direct300.S2465

def slice : Slice := ⟨8976533269, 8980004193, 28687489216, 28699134226, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216933 := by decide +kernel

def plan : Schedule 8976533269 8980004193 28687489216 28699134226 :=
  .leaf slice bounds.1

end Direct300.S2465
