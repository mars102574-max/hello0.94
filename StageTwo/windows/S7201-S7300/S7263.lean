import Direct300.Schedule

namespace Direct300.S7263

def slice : Slice := ⟨25166540510, 25169849324, 84557178867, 84568822816, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206801 := by decide +kernel

def plan : Schedule 25166540510 25169849324 84557178867 84568822816 :=
  .leaf slice bounds.1

end Direct300.S7263
