import Direct300.Schedule

namespace Direct300.S5494

def slice : Slice := ⟨19279327990, 19282677166, 63959032368, 63970676319, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209324 := by decide +kernel

def plan : Schedule 19279327990 19282677166 63959032368 63970676319 :=
  .leaf slice bounds.1

end Direct300.S5494
