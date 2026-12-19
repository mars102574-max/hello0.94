import Direct300.Schedule

namespace Direct300.S6622

def slice : Slice := ⟨23041406972, 23044729040, 77093407300, 77105051248, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207630 := by decide +kernel

def plan : Schedule 23041406972 23044729040 77093407300 77105051248 :=
  .leaf slice bounds.1

end Direct300.S6622
