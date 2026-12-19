import Direct300.Schedule

namespace Direct300.S7565

def slice : Slice := ⟨26164921356, 26168224359, 88073651588, 88085295537, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206438 := by decide +kernel

def plan : Schedule 26164921356 26168224359 88073651588 88085295537 :=
  .leaf slice bounds.1

end Direct300.S7565
