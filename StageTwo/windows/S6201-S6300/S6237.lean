import Direct300.Schedule

namespace Direct300.S6237

def slice : Slice := ⟨21760759663, 21764090379, 72610486779, 72622130728, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208170 := by decide +kernel

def plan : Schedule 21760759663 21764090379 72610486779 72622130728 :=
  .leaf slice bounds.1

end Direct300.S6237
