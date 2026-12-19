import Direct300.Schedule

namespace Direct300.S6053

def slice : Slice := ⟨21147508602, 21150843658, 70468000088, 70479644037, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208441 := by decide +kernel

def plan : Schedule 21147508602 21150843658 70468000088 70479644037 :=
  .leaf slice bounds.1

end Direct300.S6053
