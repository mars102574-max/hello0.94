import Direct300.Schedule

namespace Direct300.S5684

def slice : Slice := ⟨19915198996, 19918543204, 66171382756, 66183026705, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209013 := by decide +kernel

def plan : Schedule 19915198996 19918543204 66171382756 66183026705 :=
  .leaf slice bounds.1

end Direct300.S5684
