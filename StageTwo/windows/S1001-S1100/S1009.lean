import Direct300.Schedule

namespace Direct300.S1009

def slice : Slice := ⟨3834325995, 3837938766, 11734767853, 11746399823, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225799 := by decide +kernel

def plan : Schedule 3834325995 3837938766 11734767853 11746399823 :=
  .leaf slice bounds.1

end Direct300.S1009
