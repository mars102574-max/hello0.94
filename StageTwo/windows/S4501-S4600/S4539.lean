import Direct300.Schedule

namespace Direct300.S4539

def slice : Slice := ⟨16067865346, 16071242690, 52839060687, 52850704636, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211084 := by decide +kernel

def plan : Schedule 16067865346 16071242690 52839060687 52850704636 :=
  .leaf slice bounds.1

end Direct300.S4539
