import Direct300.Schedule

namespace Direct300.S5084

def slice : Slice := ⟨17903859067, 17907219628, 59185013113, 59196657062, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210036 := by decide +kernel

def plan : Schedule 17903859067 17907219628 59185013113 59196657062 :=
  .leaf slice bounds.1

end Direct300.S5084
