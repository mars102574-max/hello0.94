import Direct300.Schedule

namespace Direct300.S6536

def slice : Slice := ⟨22755627356, 22758951307, 76092027652, 76103671599, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207747 := by decide +kernel

def plan : Schedule 22755627356 22758951307 76092027652 76103671599 :=
  .leaf slice bounds.1

end Direct300.S6536
