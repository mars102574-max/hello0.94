import Direct300.Schedule

namespace Direct300.S7837

def slice : Slice := ⟨27062653245, 27065951225, 91240805828, 91252449776, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206124 := by decide +kernel

def plan : Schedule 27062653245 27065951225 91240805828 91252449776 :=
  .leaf slice bounds.1

end Direct300.S7837
