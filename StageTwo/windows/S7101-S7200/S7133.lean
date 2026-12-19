import Direct300.Schedule

namespace Direct300.S7133

def slice : Slice := ⟨24736226040, 24739537437, 83043465445, 83055109394, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206963 := by decide +kernel

def plan : Schedule 24736226040 24739537437 83043465445 83055109394 :=
  .leaf slice bounds.1

end Direct300.S7133
