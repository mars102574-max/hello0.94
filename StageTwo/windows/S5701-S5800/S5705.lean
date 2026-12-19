import Direct300.Schedule

namespace Direct300.S5705

def slice : Slice := ⟨19985421982, 19988765652, 66415905695, 66427549644, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208980 := by decide +kernel

def plan : Schedule 19985421982 19988765652 66415905695 66427549644 :=
  .leaf slice bounds.1

end Direct300.S5705
