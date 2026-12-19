import Direct300.Schedule

namespace Direct300.S6535

def slice : Slice := ⟨22752303382, 22755627356, 76080383703, 76092027652, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207749 := by decide +kernel

def plan : Schedule 22752303382 22755627356 76080383703 76092027652 :=
  .leaf slice bounds.1

end Direct300.S6535
