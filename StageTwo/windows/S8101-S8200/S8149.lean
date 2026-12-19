import Direct300.Schedule

namespace Direct300.S8149

def slice : Slice := ⟨28090756565, 28094049012, 94873718043, 94885361992, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205778 := by decide +kernel

def plan : Schedule 28090756565 28094049012 94873718043 94885361992 :=
  .leaf slice bounds.1

end Direct300.S8149
