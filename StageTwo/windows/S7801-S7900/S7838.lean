import Direct300.Schedule

namespace Direct300.S7838

def slice : Slice := ⟨27065951225, 27069249187, 91252449776, 91264093725, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206123 := by decide +kernel

def plan : Schedule 27065951225 27069249187 91252449776 91264093725 :=
  .leaf slice bounds.1

end Direct300.S7838
