import Direct300.Schedule

namespace Direct300.S5495

def slice : Slice := ⟨19282677166, 19286026315, 63970676319, 63982320269, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209322 := by decide +kernel

def plan : Schedule 19282677166 19286026315 63970676319 63982320269 :=
  .leaf slice bounds.1

end Direct300.S5495
