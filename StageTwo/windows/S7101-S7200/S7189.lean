import Direct300.Schedule

namespace Direct300.S7189

def slice : Slice := ⟨24921633459, 24924943737, 83695526612, 83707170561, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206893 := by decide +kernel

def plan : Schedule 24921633459 24924943737 83695526612 83707170561 :=
  .leaf slice bounds.1

end Direct300.S7189
