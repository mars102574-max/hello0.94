import Direct300.Schedule

namespace Direct300.S2358

def slice : Slice := ⟨8604770682, 8608248583, 27441473207, 27453118217, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217369 := by decide +kernel

def plan : Schedule 8604770682 8608248583 27441473207 27453118217 :=
  .leaf slice bounds.1

end Direct300.S2358
