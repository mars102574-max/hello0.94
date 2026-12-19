import Direct300.Schedule

namespace Direct300.S7640

def slice : Slice := ⟨26412594530, 26415896129, 88946947794, 88958591744, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206350 := by decide +kernel

def plan : Schedule 26412594530 26415896129 88946947794 88958591744 :=
  .leaf slice bounds.1

end Direct300.S7640
