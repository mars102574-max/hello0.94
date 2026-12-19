import Direct300.Schedule

namespace Direct300.S5369

def slice : Slice := ⟨18860469587, 18863822133, 62503538693, 62515182642, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209535 := by decide +kernel

def plan : Schedule 18860469587 18863822133 62503538693 62515182642 :=
  .leaf slice bounds.1

end Direct300.S5369
