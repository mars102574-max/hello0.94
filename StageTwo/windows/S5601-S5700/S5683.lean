import Direct300.Schedule

namespace Direct300.S5683

def slice : Slice := ⟨19911854762, 19915198996, 66159738805, 66171382756, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209015 := by decide +kernel

def plan : Schedule 19911854762 19915198996 66159738805 66171382756 :=
  .leaf slice bounds.1

end Direct300.S5683
