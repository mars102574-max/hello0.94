import Direct300.Schedule

namespace Direct300.S5743

def slice : Slice := ⟨20112463516, 20115806218, 66858375771, 66870019720, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208919 := by decide +kernel

def plan : Schedule 20112463516 20115806218 66858375771 66870019720 :=
  .leaf slice bounds.1

end Direct300.S5743
