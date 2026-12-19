import Direct300.Schedule

namespace Direct300.S6354

def slice : Slice := ⟨22150297026, 22153625054, 73972828858, 73984472807, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208002 := by decide +kernel

def plan : Schedule 22150297026 22153625054 73972828858 73984472807 :=
  .leaf slice bounds.1

end Direct300.S6354
