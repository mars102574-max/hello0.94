import Direct300.Schedule

namespace Direct300.S7262

def slice : Slice := ⟨25163231676, 25166540510, 84545534918, 84557178867, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206803 := by decide +kernel

def plan : Schedule 25163231676 25166540510 84545534918 84557178867 :=
  .leaf slice bounds.1

end Direct300.S7262
