import Direct300.Schedule

namespace Direct300.S7382

def slice : Slice := ⟨25560152083, 25563458577, 85942808846, 85954452797, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206656 := by decide +kernel

def plan : Schedule 25560152083 25563458577 85942808846 85954452797 :=
  .leaf slice bounds.1

end Direct300.S7382
