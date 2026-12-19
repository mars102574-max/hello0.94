import Direct300.Schedule

namespace Direct300.S5791

def slice : Slice := ⟨20272884674, 20276226164, 67417285342, 67428929293, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208844 := by decide +kernel

def plan : Schedule 20272884674 20276226164 67417285342 67428929293 :=
  .leaf slice bounds.1

end Direct300.S5791
