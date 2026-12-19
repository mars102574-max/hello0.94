import Direct300.Schedule

namespace Direct300.S1046

def slice : Slice := ⟨3967887942, 3971494612, 12165150728, 12176782700, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 225417 := by decide +kernel

def plan : Schedule 3967887942 3971494612 12165150728 12176782700 :=
  .leaf slice bounds.1

end Direct300.S1046
