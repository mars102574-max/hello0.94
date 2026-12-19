import Direct300.Schedule

namespace Direct300.S0093

def slice : Slice := ⟨395993708, 400000000, 1068832060, 1080286334, 11454274⟩

theorem bounds : slice.Valid ∧ slice.pages = 250394 := by decide +kernel

def plan : Schedule 395993708 400000000 1068832060 1080286334 :=
  .leaf slice bounds.1

end Direct300.S0093
