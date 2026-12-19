import Direct300.Schedule

namespace Direct300.S4313

def slice : Slice := ⟨15303711603, 15307096869, 50207466638, 50219111650, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211580 := by decide +kernel

def plan : Schedule 15303711603 15307096869 50207466638 50219111650 :=
  .leaf slice bounds.1

end Direct300.S4313
