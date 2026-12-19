import Direct300.Schedule

namespace Direct300.S5685

def slice : Slice := ⟨19918543204, 19921887387, 66183026705, 66194670657, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209012 := by decide +kernel

def plan : Schedule 19918543204 19921887387 66183026705 66194670657 :=
  .leaf slice bounds.1

end Direct300.S5685
