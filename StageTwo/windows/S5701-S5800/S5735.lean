import Direct300.Schedule

namespace Direct300.S5735

def slice : Slice := ⟨20085720985, 20089063890, 66765224176, 66776868125, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208932 := by decide +kernel

def plan : Schedule 20085720985 20089063890 66765224176 66776868125 :=
  .leaf slice bounds.1

end Direct300.S5735
