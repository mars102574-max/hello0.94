import Direct300.Schedule

namespace Direct300.S6357

def slice : Slice := ⟨22160281042, 22163609002, 74007760706, 74019404655, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207998 := by decide +kernel

def plan : Schedule 22160281042 22163609002 74007760706 74019404655 :=
  .leaf slice bounds.1

end Direct300.S6357
