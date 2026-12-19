import Direct300.Schedule

namespace Direct300.S7297

def slice : Slice := ⟨25279029176, 25282337323, 84953073150, 84964717098, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206760 := by decide +kernel

def plan : Schedule 25279029176 25282337323 84953073150 84964717098 :=
  .leaf slice bounds.1

end Direct300.S7297
