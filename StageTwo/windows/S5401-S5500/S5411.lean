import Direct300.Schedule

namespace Direct300.S5411

def slice : Slice := ⟨19001253081, 19004604485, 62992584570, 63004228519, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209463 := by decide +kernel

def plan : Schedule 19001253081 19004604485 62992584570 63004228519 :=
  .leaf slice bounds.1

end Direct300.S5411
