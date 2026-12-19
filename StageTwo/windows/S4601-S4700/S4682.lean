import Direct300.Schedule

namespace Direct300.S4682

def slice : Slice := ⟨16550496581, 16553869318, 54504145451, 54515789400, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210797 := by decide +kernel

def plan : Schedule 16550496581 16553869318 54504145451 54515789400 :=
  .leaf slice bounds.1

end Direct300.S4682
